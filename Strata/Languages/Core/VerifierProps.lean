/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PipelineVerifySound
public import Strata.Languages.Core.PipelineUnitChainProps
public import Strata.Languages.Core.PipelinePhaseUnitsProps
public import Strata.Languages.Core.PipelineRunRecordsProps
public import Strata.Transform.GenOpaqueTypeParams
public import Strata.Transform.MonomorphizeFunctions
public import Strata.Languages.Core.EnvProps
import all Strata.Languages.Core.Counterexample.BackLinkTargetLinksProps
import all Strata.Languages.Core.Counterexample.BackLinkPhasesProps
import Strata.Languages.Core.Counterexample.BackLinkExactFilterProps
import Strata.Languages.Core.Counterexample.BackLinkExactNondetProps
import Strata.Languages.Core.Counterexample.BackLinkExactInsertProps
import Strata.Languages.Core.Counterexample.BackLinkExactTermCheckProps
import all Strata.Languages.Core.Verifier
import all Strata.DL.Imperative.SMTUtils
import Strata.Languages.Core.Counterexample.ModelAnonymousProps
import Strata.Languages.Core.Counterexample.DivZeroProps
import Strata.Languages.Core.Counterexample.ProbesProps
import Strata.Languages.Core.DataLitsProps
import Strata.Languages.Core.FactoryWF
import all Strata.Languages.Core.PipelinePhase
import all Strata.Languages.Core.PipelineUnitChain
import all Strata.Languages.Core.RuntimeCompositionProof
import all Strata.Languages.Core.Counterexample.BackLinkTargetLinks
import all Strata.Transform.GenOpaqueTypeParams
import all Strata.Transform.MonomorphizeFunctions
import all Strata.Transform.NondetElim
import all Strata.Transform.Simplify
import all Strata.Transform.DeadDefElim
import all Strata.Transform.WPRewriteLoop
import all Strata.Languages.Core.ObligationExtraction
import Strata.Languages.Core.ObligationExtractionProps
import all Strata.DL.Lambda.LState
import all Strata.DL.Lambda.Factory
import all Strata.Languages.Core.Env
import all Strata.Transform.WP.WPCoreProgram
import all Strata.Transform.SSA.SSACoreProgram
import all Strata.Transform.CoreTypeCheck
import all Strata.Transform.CFGLoopElim
import Strata.Languages.Core.PipelinePhaseNamesProps

open Imperative.StmtLift hiding CexValidity
open Core.StmtLift

/-! # Per-level validity of the production pipeline

Each phase wiring of `coreLinkedPhases` preserves outcome validity at the pairs its
back-link relates (the `*_linkPreservesAt` lemmas, one per wiring); they compose into the per-level
validity below.

Key theorems:

* `filterProceduresCexLink_linkPreservesAtT`, `termCheckCexLink_linkPreservesAtT`,
  `nondetElimCexLink_linkPreservesAtT` — the identity- and `nondetElim`-certificate
  wirings are valid at any pair for a declaration-check target, and at a pair their
  certificate relates for any other target;
* `coreStatementLinkedPhases_levelsOKT`, `coreLinkedPhases_levelsOKT` — along a run of
  `coreStatementLinkedPhases` or `coreLinkedPhases`, every level is valid for the target it
  lifts, for all options;
* `coreLinkedPhases_procLemmaNamesUnique`, `coreTypeCheckPhases_procLemmaNamesUnique` — a run
  of `coreLinkedPhases` keeps unique procedure and lemma names unique, and a run of
  `coreTypeCheckPhases` makes them unique;
* `splitAfterTypeCheck_corePipelinePhases` — the default order split after type checking, as
  the verifier splits it, gives `coreTypeCheckPhases` and `coreLinkedPhases`;
* `verify_counterexample_sound_pipeline` — the end-to-end statement on the production
  pipeline with no premise about its levels;
* `verify_counterexample_sound_pipeline_of_source` — the same from the source program, through
  a run of the leading phases up to type checking;
* `verify_counterexample_sound_pipeline_divZero` — the same at the factory extended at a zero
  divisor (`extendDivZero`), from a well-formed factory without Boolean constructors;
* `verify_counterexample_sound_pipeline_lift` — the same at the factory `verify` lifts with
  when nothing was probed, that one extended with the anonymous values of the valuation
  (`VCResult.anonFactory`);
* `verify_counterexample_sound_pipeline_probes` — the same at the factory `verify` lifts with,
  extended with the values the gated check's model gives the probed applications
  (`extendProbes`, and `extendModelDivZero` at an integer zero divisor);
* `verify_counterexample_sound_pipeline_probes_dataLits` — the same at the factory `verify`
  lifts with, probes included, that one with its map and sequence operations extended to
  datatype values (`extendDataLits`);
* `extractVerifiedObligations_eq_linked` — on a program whose linked extraction succeeds,
  the verifier's extraction is the linked extraction, every obligation with its back-link;
* `extractVerifiedObligations_fst` — without their back-links, the obligations of
  `extractVerifiedObligations` are those of `extractObligations`;
* `liftCounterexample_factory_irrelevant` — the lift of a result with no gated model does not
  depend on its factory;
* `VCResult.withProbedCheck_gatedHasModel` — the outcome after the probed check is the result's
  own or one whose gated answer is the probed one, which has a model;
* `VCResult.withProbedCheck_readsNoMore` — the probed second check keeps the obligation and
  check mode of a result, and a result that passes deductively (`isSuccess`) after it passed
  before it; a cover, which passes on satisfiability, can go from not passing to passing;
* `VCResult.afterProbedCheck_fst` — the result the pipeline keeps after a probed check is the
  first one or that one with the probed check (`withProbedCheck`), so a validity unsat it
  reports comes only from the back end's own query;
* `VCResult.withProbedCheck_of_not_gatedHasModel` — a probed check whose gated answer carries
  no model leaves the result exactly as it was;
* `liftCounterexample_reconstruction_facts` — the lift's reconstruction does not depend on the
  source program's facts it is given;
* `composeCFGLinksNoLink_fst` — the lift through CFG back-links that records why it stops
  lifts as `CexLift.composeRuntime`;
* `VCResult.liftCheckedWithin_gated_not_sat` — a replay the contract guard rejects is not
  reported failing;
* `VCResult.demoteSat_gated`, `VCResults.demoteUnprovedTermination_only_demotes` — the
  recursive-definition rule only turns a `sat` gated check into `unknown` with its model;
* `VCResult.isSuccess_failedParts`, `VCResult.isSuccess_failedPartResults`,
  `VCResult.isSuccess_callSites`, `VCResult.isSuccess_memberIds` and their `assertId_*`
  counterparts — the fields a result lists only for its message leave whether it passes and the
  assertion it is for unchanged;
* `buildEnv_constrsNotBool` — building the evaluation environment of a program from a
  factory without Boolean constructors gives one without Boolean constructors, when no
  datatype of the program is named `bool`;
* `buildEnv_constrsNotBool_funcs` — the same when `buildEnv` also registers the program's
  functions, none of which is a constructor producing a Boolean;
* `Program.eraseStatementMetaData_tagStatements` — tagging a program's statements
  (`Program.tagStatements`) changes only their metadata;
* `transformPipelinePhases_termCheck_segment` — the verification pipeline runs type checking,
  the desugaring of `assert`s, ascription erasure, phases that keep recursive blocks, then
  `termCheck`. -/

namespace Core

open Imperative

public section

/-- The `nondetElim` back-link between `input` and `output` is the exact link of `nondetElimCert`
    at the guard base of `input` (`NondetElim.chosenPrefix`) and the number 0 the guards are
    numbered from. -/
private theorem nondetElimCexLink_build [LiftWorkBudget] (phase : PipelinePhase)
    (input output : Program) :
    (nondetElimCexLink phase).buildBackLink input output =
      .linked fun t _ π => exactTargetBackLink π "nondetElim"
        (nondetElimCert (NondetElim.chosenPrefix input) 0 π π) t := by
  simp only [nondetElimCexLink, nondetElimCertWith_eq]
  rfl

/-- `insBuildWith` is `insBuild`, whatever the facts. -/
private theorem insBuildWith_eq [LiftWorkBudget] (name : String) (ext : String → Bool)
    (facts : Option
    (InsUnitFacts ext))
    (t : Target) (π : String → Option Procedure) :
    insBuildWith name ext facts t π = insBuild name ext t π := by
  simp only [insBuildWith, insBuild, insCertWith_eq]

section LinkValidity
open _root_.Lambda Strata.SMT Strata

/-- Every value `symEvalWithOlds` binds is one its parameter values `pv` bind. -/
private theorem symEvalWithOlds_mem {proc : Procedure}
    {pv : List (CoreIdent × Option Expression.Expr)} {y : CoreIdent} {r : Option Expression.Expr}
    (h : (y, r) ∈ symEvalWithOlds proc pv) : ∃ z, (z, r) ∈ pv := by
  simp only [symEvalWithOlds, List.mem_append, List.mem_filterMap] at h
  rcases h with h | ⟨g, -, hg⟩
  · exact ⟨y, h⟩
  · obtain ⟨r', hr', he⟩ := Option.map_eq_some_iff.1 hg
    obtain ⟨l₁, l₂, hl, -⟩ := List.lookup_eq_some_iff.1 hr'
    obtain ⟨-, rfl⟩ := Prod.mk.inj he
    exact ⟨g, hl ▸ List.mem_append_right l₁ (List.mem_cons_self ..)⟩

/-- The seeded entry store of a unit is closed when the obligation-program store is: its
    values are the store's values or default values of the factory. -/
private theorem symEvalSeedStore_closed (F : @Lambda.Factory CoreLParams) (proc : Procedure)
    (st : Statements) (vars : List CoreIdent) {σ : RStore Expression}
    (h : StoreClosed σ) :
    StoreClosed (symEvalSeedStore (symEvalWithOlds proc (symEvalParamVals F proc vars σ))
      (Imperative.Block.definedVars st false) σ) := by
  intro y v hy
  simp only [symEvalSeedStore] at hy
  split at hy
  · rename_i hr
    obtain ⟨l₁, l₂, hl, -⟩ := List.lookup_eq_some_iff.1 (hy ▸ hr)
    have hm := hl ▸ List.mem_append_right l₁ (List.mem_cons_self ..)
    obtain ⟨_, hpv⟩ := symEvalWithOlds_mem hm
    obtain ⟨⟨x, ty⟩, -, hxr⟩ := List.mem_map.1 hpv
    rcases Option.or_eq_some_iff.1 (Prod.mk.inj hxr).2 with hv | ⟨-, hd⟩
    · simp only [symEvalValueAt, Option.orElse] at hv
      split at hv
      · rename_i hb; obtain ⟨n, -, hn⟩ := Option.bind_eq_some_iff.1 (hv ▸ hb); exact h n _ hn
      · obtain ⟨n, -, hn⟩ := List.mem_filterMap.1 (List.mem_of_getElem? hv)
        exact h n _ hn
    · exact Lambda.isValue_getVars_nil F _ (defaultValueIn_isCanonical _ _ _ hd)
  · split at hy
    · cases hy
    · exact h y v hy

/-- Reading a closed store through the renumbering of generated names with any offsets gives a
    closed store. -/
private theorem symEvalLocalNamesOff_closed (off : String → Nat)
    (vars : List CoreIdent) {σ : RStore Expression} (h : StoreClosed σ) :
    StoreClosed (symEvalLocalNamesOff off vars σ).2 := by
  intro y v hy
  simp only [symEvalLocalNamesOff] at hy
  split at hy <;> exact h _ v hy

/-- Replacing the head by a slice whose store `seed` computes, closed whenever the head's
    store is, keeps every slice of the outcome well-formed. -/
private theorem seedHead_wf
    (seed : IEnv Expression → RStore Expression × List Expression.Expr)
    (hs : ∀ env, StoreClosed env.store.get → StoreClosed (seed env).1)
    (o : BackLinkOutcome Expression Command)
    (hwf : ∀ x ∈ o.chain, CexWF x) : ∀ x ∈ (seedHead seed o).chain, CexWF x := by
  unfold seedHead
  split
  · exact hwf
  · have henv := CfgWF.getEnv (hwf _ (BackLinkOutcome.mem_chain_of_head ‹_›))
    simp_all [CexLift.Outcome.chain, CexWF, EnvWF]

/-- `topSliceBackLink` returns an outcome valid at the unit for any target from every incoming
    outcome whose chain elements are well-formed: its lone slice is the well-formed top of the
    unit. -/
private theorem topSliceBackLink_valid_of_wf (π : String → Option Procedure) (name : String)
    (t : Target) (st : List Statement) (o : BackLinkOutcome Expression Command)
    (hwf : ∀ x ∈ o.chain, CexWF x) :
    ValidOutcomeOf (genuineFeasibleT π) t st ((topSliceBackLink name).lift st o) := by
  simp only [topSliceBackLink, List.isEmpty_iff]
  have hhead := @headEnv_wf o
  (repeat' split) <;> grind [CexLift.Valid, CexLift.Outcome.chain, CexLift.Outcome.empty, CexWF,
    isTopLevelAt, directSourceEnv, completeStore_closed, CfgWF, EnvWF, IStore.get_ofStore]

/-- The link of a phase of the VC-generation tail, built at any upstream target, lifts an
    outcome valid for any downstream target to one valid for the upstream target, for any
    forward map `T`, when the phase's seed keeps every slice well-formed: the replaying link
    re-validates its claim, and the carrying link claims nothing. -/
private theorem vcTailBuild_preserves [LiftWorkBudget] (name : String) (replay : Bool)
    (seed : AssertId Expression → Statements → BackLinkOutcome Expression Command → Nat →
      BackLinkOutcome Expression Command × Nat)
    (hseed : ∀ a st o w, (∀ x ∈ o.chain, CexWF x) → ∀ x ∈ (seed a st o w).1.chain, CexWF x)
    (π : String → Option Procedure) (t t' : Target)
    (T : List (Stmt Expression Command) → Option (List (Stmt Expression Command))) :
    BackLinkPreservesT π t t' T (vcTailBuild name replay seed t' π) := by
  cases t' <;> try (simp only [vcTailBuild]; apply_rules [directTargetBackLink_preserves, name])
  rename_i a
  intro st _ _ o ⟨_, _, hwf⟩
  simp only [vcTailBuild]
  rcases hsw : seed a st o liftWorkBudget with ⟨o', w⟩
  have hs := hsw ▸ hseed a st o liftWorkBudget hwf
  apply CexLift.valid_withLower
  split
  · exact @directAssertionBackLink_valid_of_wf ⟨w⟩ π a name st _ hs
  · exact topSliceBackLink_valid_of_wf π name _ st _ hs

/-- symbolicEval's seed with precomputed renumbering offsets keeps every slice of the outcome
    well-formed. -/
private theorem symbolicEvalSeedWith_wf (offsets : Thunk SymEvalOffsets)
    (units : Thunk (Std.HashMap (List String) (Array (Statements × Procedure × Thunk Unit))))
    (paths : Thunk PathSourcesIndex) (a : AssertId Expression) (st : Statements)
    (o : BackLinkOutcome Expression Command) (hwf : ∀ x ∈ o.chain, CexWF x) :
    ∀ x ∈ (symbolicEvalSeedWith offsets units paths a st o).chain, CexWF x := by
  unfold symbolicEvalSeedWith
  split
  · exact seedHead_wf _ (fun _ hs => symEvalSeedStore_closed _ _ _ _
      (symEvalLocalNamesOff_closed _ _ hs)) _ hwf
  · exact hwf

/-- The guarded entry store of a closed obligation-program store is closed: its values are the
    store's values or default values of the factory. -/
private theorem ssaEntryStore_closed (F : @Lambda.Factory CoreLParams)
    (tys : Imperative.WP.Tys Expression)
    (ρ0 : Imperative.WP.Ren Expression) (locals : List CoreIdent) {σ : RStore Expression}
    (h : StoreClosed σ) : StoreClosed (WP.ssaEntryStore F tys ρ0 locals σ) := by
  intro x v hx
  simp only [WP.ssaEntryStore] at hx
  split at hx
  · rename_i y _
    cases hσ : σ y with
    | some w =>
      simp only [hσ, Option.orElse_some, Option.some.injEq] at hx
      exact hx ▸ h y w hσ
    | none =>
      simp only [hσ, Option.orElse_none, Option.bind_eq_some_iff] at hx
      obtain ⟨_, -, _, -, hd⟩ := hx
      exact Lambda.isValue_getVars_nil F _ (defaultValueIn_isCanonical _ _ _ hd)
  · split at hx
    · cases hx
    · exact h x v hx

/-- The outcome prepared for the WP phase's input keeps every slice well-formed. -/
private theorem wpSeedHead_wf
    (units : Thunk (List (Statements × Procedure ×
      Thunk (Except String (Imperative.WP.WOut Expression)))))
    (st : Statements) (o : BackLinkOutcome Expression Command) (w : Nat)
    (hwf : ∀ x ∈ o.chain, CexWF x) :
    ∀ x ∈ (wpSeedHead units st o w).1.chain, CexWF x := by
  unfold wpSeedHead
  repeat' split
  all_goals first
    | exact hwf
    | exact seedHead_wf _ (fun _ h => h) _ hwf

/-- The outcome prepared for the SSA phase's input keeps every slice well-formed. -/
private theorem ssaSeedHead_wf
    (units : Thunk (List (Statements × Procedure ×
      Thunk (Except String (Imperative.WP.Ren Expression × Imperative.WP.SOut Expression)))))
    (a : Imperative.AssertId Expression)
    (st : Statements) (o : BackLinkOutcome Expression Command) (w : Nat)
    (hwf : ∀ x ∈ o.chain, CexWF x) :
    ∀ x ∈ (ssaSeedHead units a st o w).1.chain, CexWF x := by
  unfold ssaSeedHead
  repeat' split
  all_goals first
    | exact hwf
    | exact seedHead_wf _ (fun env h => ssaEntryStore_closed env.factory _ _ _ h) _ hwf

/-- Gap filling for the input of a phase that erases `init`s keeps the environment
    well-formed: it keeps the factory and binds only default values, which are canonical. -/
private theorem InitErasure.fillDefaults_wf (st : Statements) {env : IEnv Expression}
    (h : EnvWF env) : EnvWF (InitErasure.fillDefaults st env) := by
  obtain ⟨σ, F⟩ := env
  obtain ⟨hF, hσ⟩ := h
  simp only [InitErasure.fillDefaults]
  generalize (st.allExprs.flatMap _) = fvs
  induction fvs generalizing σ with
  | nil => exact ⟨hF, hσ⟩
  | cons p _ ih =>
    simp only [List.foldl_cons]
    (repeat' split) <;> try exact ih _ hF hσ
    rename_i hv
    obtain ⟨ty, -, hty⟩ := Option.bind_eq_some_iff.1 hv
    have hσ' := hσ.update p.fst (isValue_getVars_nil _ _ (defaultValueIn_isCanonical F _ _ hty))
    exact ih _ hF (by simpa [IStore.get_ofStore] using hσ')

/-- The outcome prepared for the input of a phase that erases `init`s keeps every slice
    well-formed. -/
private theorem initErasureSeedHead_wf
    (units : Thunk (List (Statements × Procedure × Thunk (Std.HashSet CoreIdent))))
    (st : Statements) (o : BackLinkOutcome Expression Command) (w : Nat)
    (hwf : ∀ x ∈ o.chain, CexWF x) :
    ∀ x ∈ (initErasureSeedHead units st o w).1.chain, CexWF x := by
  unfold initErasureSeedHead
  split
  · have henv := CfgWF.getEnv (hwf _ (BackLinkOutcome.mem_chain_of_head ‹_›))
    simp_all [CexLift.Outcome.chain, CexWF, InitErasure.fillDefaults_wf]
  · exact hwf

/-- The insertion builder preserves outcome validity (`ValidOutcomeOf (genuineFeasibleT π)`)
    along every forward map `T` keeping the target: the certificate link for an assertion
    target whose label `ext` does not reserve, the direct link for a reserved one, the checked
    certificate translation otherwise. -/
private theorem insBuild_preserves [LiftWorkBudget] (name : String) (ext : String → Bool)
    (π : String → Option Procedure) (t : Target)
    (T : List (Stmt Expression Command) → Option (List (Stmt Expression Command))) :
    BackLinkPreservesT π t t T (insBuild name ext t π) := by
  cases t with
  | assert a =>
    refine backLinkPreservesT_assert ?_
    simp only [insBuild]
    split
    · exact directAssertionBackLink_preserves π a _ _
    · exact orElseIfEmpty_preserves π a (guardEmptyUnit_preserves π a
        (insExactBackLink_backLinkPreserves _ π a (by grind) T _))
        (directAssertionBackLink_preserves π a _ _)
  | _ => exact exactCheckedTargetLink_preserves π _ (insCert ext π π T) _ _

/-- The insertion builder, at any downstream target, preserves validity for a target that
    is not an assertion (the checked translation uses only the incoming outcome's shape and
    well-formedness). -/
private theorem insBuild_nonAssert_preserves [LiftWorkBudget] (name : String) (ext : String → Bool)
    (π : String → Option Procedure) (t t' : Target) (ht' : ∀ a, t' ≠ .assert a)
    (T : List (Stmt Expression Command) → Option (List (Stmt Expression Command))) :
    BackLinkPreservesT π t t' T (insBuild name ext t' π) := by
  cases t'
  case assert a => exact absurd rfl (ht' a)
  all_goals exact exactCheckedTargetLink_preserves π name (insCert ext π π T) t _

/-- A linked carrier is valid at a pair when, for every downstream target and procedure
    name, its link built at the rewritten target is valid for it. -/
private theorem linkPreservesAt_linked_rewrite (π : String → Option Procedure)
    (build : Target → Option String → (String → Option Procedure) →
      BackLink Expression Command Command)
    (sourceUnit : Target → Option String → List (Stmt Expression Command))
    (upstream : Target → Option String → Target) {a b : List Statement}
    (h : ∀ t n, BackLinkPreservesT π t (upstream t n) (unitStep a b) (build (upstream t n) n π)) :
    LinkPreservesAt π (.linked build sourceUnit upstream) a b := fun n t => h t n

/-- A linked runtime link preserving every target at its upstream rewrite is valid at a pair,
    whatever programs it records. -/
private theorem cel_lpRw {π : String → Option Procedure}
    {build : Target → Option String → (String → Option Procedure) →
      BackLink Expression Command Command}
    {sourceUnit : Target → Option String → List (Stmt Expression Command)}
    {upstream : Target → Option String → Target} {a b : List Statement} {input output : Program}
    (h : ∀ t n, BackLinkPreservesT π t (upstream t n) (unitStep a b) (build (upstream t n) n π)) :
    LinkPreservesAt π ((RuntimeBackLink.linked build sourceUnit upstream).withPrograms input
        output) a b :=
  (linkPreservesAt_withPrograms ..).2 (linkPreservesAt_linked_rewrite π _ _ _ h)

/-- A linked runtime link without target rewrite preserving every target is valid at a pair,
    whatever programs it records. -/
private theorem cel_lpId {π : String → Option Procedure}
    {build : Target → Option String → (String → Option Procedure) →
      BackLink Expression Command Command}
    {sourceUnit : Target → Option String → List (Stmt Expression Command)}
    {a b : List Statement} {input output : Program}
    (h : ∀ t n, BackLinkPreservesT π t t (unitStep a b) (build t n π)) :
    LinkPreservesAt π ((RuntimeBackLink.linked build sourceUnit fun t _ => t).withPrograms input
        output) a b :=
  (linkPreservesAt_withPrograms ..).2 (linkPreservesAt_linked_id π _ _ fun n t => h t n)

/-- The direct wiring is valid at every unit pair. -/
private theorem withDirectCexLink_linkPreservesAt [LiftWorkBudget] (phase : PipelinePhase)
    (π : String → Option Procedure) (input output : Program) (a b : List Statement) :
    LinkPreservesAt π (((withDirectCexLink phase).buildBackLink input output).withPrograms
      input output) a b := cel_lpId fun t _ => directTargetBackLink_preserves π _ t t _

/-- symbolicEval's wiring is valid at every unit pair. -/
private theorem symbolicEvalCexLink_linkPreservesAt [LiftWorkBudget] (phase : PipelinePhase)
    (π : String → Option Procedure) (input output : Program) (a b : List Statement) :
    LinkPreservesAt π (((symbolicEvalCexLink phase).buildBackLink input output).withPrograms
      input output) a b := fun _ t =>
    vcTailBuild_preserves _ _ _ (fun a st o _ => symbolicEvalSeedWith_wf _ _ _ a st o) π t _ _


/-- The closed part of a store is closed. -/
private theorem closedPart_closed (σ : RStore Expression) : StoreClosed (closedPart σ) := by
  intro y v hy
  simp only [closedPart, Option.filter_eq_some_iff] at hy
  simpa using hy.2

/-- The path explorer's seed keeps every slice of the outcome well-formed: the store it seeds
    is closed (`closedPart`); an outcome it empties has no slice. -/
private theorem symExecSeedWith_wf (runs : Thunk (Std.HashMap String
      (Thunk (SymExec.Result × Std.HashMap String
        (Array (Imperative.MetaData Expression × SymExec.PcTrie))))))
    (units : Thunk (Std.HashMap (List String) (Array (Statements × Procedure × Thunk Unit))))
    (a : AssertId Expression) (st : Statements) (o : BackLinkOutcome Expression Command)
    (w : Nat) (hwf : ∀ x ∈ o.chain, CexWF x) :
    ∀ x ∈ (symExecSeedWith runs units a st o w).1.chain, CexWF x := by
  unfold symExecSeedWith
  split
  · split
    · split
      · exact hwf
      · dsimp only
        split
        · exact seedHead_wf _ (fun _ _ => closedPart_closed _) o hwf
        · intro x hx
          simp [CexLift.Outcome.empty, CexLift.Outcome.chain] at hx
    · exact hwf
  · exact hwf

/-- The path explorer's rerun of a program (`symExecRuns`) succeeds whenever its obligation
    program for that program does, at the same options, functions and merge policy: both
    evaluate the same declarations (`symExecDeclProgram`) the same way, and that evaluation is
    the rerun's only failure. -/
private theorem symExecRuns_ok_of_obligationProgram (options : VerifyOptions) (program : Program)
    (moreFns : Lambda.Factory CoreLParams) (policy : Option SymExec.MergePolicy)
    (free : Bool) (r : Program × Statistics × List String)
    (h : symExecObligationProgramWithPrefixes options program moreFns policy free = .ok r) :
    ∃ v, symExecRuns options program moreFns policy = .ok v := by
  unfold symExecObligationProgramWithPrefixes at h
  unfold symExecRuns
  cases he : evalProgramDeclsWithEnv options (symExecDeclProgram program) moreFns with
  | error e =>
    cases hf : SymExec.failedRequires program <;>
      simp [hf, he, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  | ok v =>
    clear h
    simp only [he]
    exact ⟨_, rfl⟩

/-- The path explorer's wiring is valid at every unit pair. -/
private theorem symExecCexLink_linkPreservesAt [LiftWorkBudget] (options : VerifyOptions)
    (moreFns : @Lambda.Factory CoreLParams) (policy : Option SymExec.MergePolicy)
    (π : String → Option Procedure) (input output : Program) (a b : List Statement) :
    LinkPreservesAt π (((symExecCexLink options moreFns policy).buildBackLink input
      output).withPrograms input output) a b := fun _ t =>
    vcTailBuild_preserves _ _ _ (symExecSeedWith_wf _ _) π t _ _

/-- The unchanged-unit exact link at one table, with the unchanged-unit certificate over
    targets, preserves every target at itself, for any forward map: the certificates' own map is
    a phantom of their types, so the link is the same function whichever map the certificates are
    built at. -/
private theorem cel_unchAny [LiftWorkBudget] (π : String → Option Procedure) (name : String)
    (t : Target)
    (T : List Statement → Option (List Statement)) :
    BackLinkPreservesT π t t T (unchangedUnitTargetLink π name t) :=
  exactTransportTargetLink_preserves π name (ExactCert.ofUnchangedUnit (π' := π) (π := π)
    (isReplaySimulation_of_sub fun _ _ h => h) T) (ExactCert.ofUnchangedUnitT π T)
    (fun a => unchangedExactBackLink_preserves π a T _) rfl t

/-- `unchangedLabelBuild` lifts an outcome valid for a target to one valid for the same target,
    for any forward map, whichever procedures' units `unch` reports unchanged: where it reports
    the unit unchanged the unchanged-unit certificate carries the chain, and elsewhere the
    direct link claims from the input unit. -/
private theorem unchangedLabelBuild_preserves [LiftWorkBudget] (unch : String → Bool)
    (name : String) (π : String → Option Procedure) (t : Target) (n : Option String)
    (T : List Statement → Option (List Statement)) :
    BackLinkPreservesT π t t T (unchangedLabelBuild unch name t n π) := by
  rcases t with t | _ | _ | _ <;> rcases n with _ | n
  all_goals first
    | exact cel_unchAny _ _ _ _
    | exact @cel_unchAny ⟨0⟩ _ _ _ _
    | skip
  cases h : unch n
  · simp only [unchangedLabelBuild, Option.all_some, h, Bool.false_eq_true, ↓reduceIte]
    exact directTargetBackLink_preserves _ _ _ _ _
  · simp only [h, ↓reduceIte, unchangedLabelBuild, Option.all_some]
    exact @cel_unchAny ⟨0⟩ _ _ _ _

/-- The wiring of a phase that keeps labels and may rewrite expressions is valid at every
    unit pair. -/
private theorem unchangedLabelCexLink_linkPreservesAt [LiftWorkBudget] (phase : PipelinePhase)
    (π : String → Option Procedure) (input output : Program) (a b : List Statement) :
    LinkPreservesAt π (((unchangedLabelCexLink phase).buildBackLink input output).withPrograms
      input output) a b := cel_lpRw fun t n => unchangedLabelBuild_preserves _ _ π t n _

/-- The wiring of `noLiftCexLink` is valid at every unit pair: its link lifts every outcome to
    the empty outcome, which is valid at every unit. -/
private theorem noLiftCexLink_linkPreservesAt [LiftWorkBudget] (phase : PipelinePhase)
    (π : String → Option Procedure) (input output : Program) (a b : List Statement) :
    LinkPreservesAt π (((noLiftCexLink phase).buildBackLink input output).withPrograms
      input output) a b :=
  fun _ t st _ _ _ _ => validOutcomeT_empty π t st

/-- `stringsToSmtBuild` lifts an outcome valid for a target to one valid for the same target,
    for any forward map, whichever units `unch` reports unchanged: the unchanged-unit
    certificate where it reports the unit unchanged, and the empty outcome elsewhere. -/
private theorem stringsToSmtBuild_preserves [LiftWorkBudget] (unch : Option String → Bool)
    (name : String) (π : String → Option Procedure) (t : Target) (n : Option String)
    (T : List Statement → Option (List Statement)) :
    BackLinkPreservesT π t t T (stringsToSmtBuild unch name t n π) := by
  unfold stringsToSmtBuild
  cases h : unch n
  · simp only [h, Bool.not_false, ↓reduceIte]
    intro u _ _ _ _
    exact validOutcomeT_empty π t u
  · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact cel_unchAny _ _ _ _

/-- The wiring of `stringsToSmt` is valid at every unit pair: the unchanged-unit link where its
    input has only SMT-LIB strings, and otherwise, at each target, the unchanged-unit link or the
    empty outcome, which is valid at every unit. -/
private theorem stringsToSmtCexLink_linkPreservesAt [LiftWorkBudget]
    (phase : PipelinePhase) (π : String → Option Procedure) (input output : Program)
    (a b : List Statement) :
    LinkPreservesAt π (((stringsToSmtCexLink phase).buildBackLink input output).withPrograms
      input output) a b := by
  unfold stringsToSmtCexLink
  by_cases h : input.onlySmtStrings = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;>
    exact cel_lpId fun t n => stringsToSmtBuild_preserves _ _ π t n _

/-- The target map of the wiring of `stringsToSmt` does not depend on the share. -/
private theorem stringsToSmtCexLink_upstream [LiftWorkBudget] (phase : PipelinePhase)
    (input output : Program) :
    ((stringsToSmtCexLink phase).buildBackLink input output).upstream =
      (@PipelinePhase.buildBackLink (stringsToSmtCexLink phase) ⟨0⟩ input output).upstream := by
  unfold stringsToSmtCexLink
  by_cases h : input.onlySmtStrings = true <;>
    simp only [h, ↓reduceIte, Bool.false_eq_true, CexLift.RuntimeLink.upstream]

/-- The target map of the wiring `noLiftCexLink` does not depend on the share. -/
private theorem noLiftCexLink_upstream [LiftWorkBudget] (phase : PipelinePhase)
    (input output : Program) :
    ((noLiftCexLink phase).buildBackLink input output).upstream =
      (@PipelinePhase.buildBackLink (noLiftCexLink phase) ⟨0⟩ input output).upstream := by
  simp only [noLiftCexLink, CexLift.RuntimeLink.upstream]

/-- The target map of the wiring `withDirectCexLink` does not depend on the share. -/
private theorem withDirectCexLink_upstream [LiftWorkBudget] (phase : PipelinePhase)
    (input output : Program) :
    ((withDirectCexLink phase).buildBackLink input output).upstream =
      (@PipelinePhase.buildBackLink (withDirectCexLink phase) ⟨0⟩ input output).upstream := by
  simp only [withDirectCexLink, CexLift.RuntimeLink.upstream]

/-- The target map of the wiring `unchangedLabelCexLink` does not depend on the share. -/
private theorem unchangedLabelCexLink_upstream [LiftWorkBudget] (phase : PipelinePhase)
    (input output : Program) :
    ((unchangedLabelCexLink phase).buildBackLink input output).upstream =
      (@PipelinePhase.buildBackLink (unchangedLabelCexLink phase) ⟨0⟩ input output).upstream := by
  simp only [unchangedLabelCexLink, CexLift.RuntimeLink.upstream]

/-- The target map of the wiring `headOnlyCexLink` does not depend on the share. -/
private theorem headOnlyCexLink_upstream [LiftWorkBudget] (phase : PipelinePhase)
    (input output : Program) :
    ((headOnlyCexLink phase).buildBackLink input output).upstream =
      (@PipelinePhase.buildBackLink (headOnlyCexLink phase) ⟨0⟩ input output).upstream := by
  simp only [headOnlyCexLink, CexLift.RuntimeLink.upstream]

/-- The target map of the wiring `segmentTopCexLink` does not depend on the share. -/
private theorem segmentTopCexLink_upstream [LiftWorkBudget] (phase : PipelinePhase)
    (input output : Program) :
    ((segmentTopCexLink phase).buildBackLink input output).upstream =
      (@PipelinePhase.buildBackLink (segmentTopCexLink phase) ⟨0⟩ input output).upstream := by
  simp only [segmentTopCexLink, CexLift.RuntimeLink.upstream]

/-- The target map of the wiring `precondElimCexLink` does not depend on the share. -/
private theorem precondElimCexLink_upstream [LiftWorkBudget] (phase : PipelinePhase)
    (input output : Program) :
    ((precondElimCexLink phase).buildBackLink input output).upstream =
      (@PipelinePhase.buildBackLink (precondElimCexLink phase) ⟨0⟩ input output).upstream := by
  simp only [precondElimCexLink, insCexLinkIn, CexLift.RuntimeLink.upstream]

/-- The target map of the wiring `insertLoopInvCexLink` does not depend on the share. -/
private theorem insertLoopInvCexLink_upstream [LiftWorkBudget] (phase : PipelinePhase)
    (input output : Program) :
    ((insertLoopInvCexLink phase).buildBackLink input output).upstream =
      (@PipelinePhase.buildBackLink (insertLoopInvCexLink phase) ⟨0⟩ input output).upstream := by
  simp only [insertLoopInvCexLink, insCexLinkIn, CexLift.RuntimeLink.upstream]

/-- The target map of the wiring `loopElimCexLink` does not depend on the share. -/
private theorem loopElimCexLink_upstream [LiftWorkBudget] (phase : PipelinePhase)
    (input output : Program) :
    ((loopElimCexLink phase).buildBackLink input output).upstream =
      (@PipelinePhase.buildBackLink (loopElimCexLink phase) ⟨0⟩ input output).upstream := by
  simp only [loopElimCexLink, CexLift.RuntimeLink.upstream]

/-- The target map of the wiring `symbolicEvalCexLink` does not depend on the share. -/
private theorem symbolicEvalCexLink_upstream [LiftWorkBudget] (phase : PipelinePhase)
    (input output : Program) :
    ((symbolicEvalCexLink phase).buildBackLink input output).upstream =
      (@PipelinePhase.buildBackLink (symbolicEvalCexLink phase) ⟨0⟩ input output).upstream := by
  simp only [symbolicEvalCexLink, CexLift.RuntimeLink.upstream]

/-- The target map of the wiring `declObligationsCexLink` does not depend on the share. -/
private theorem declObligationsCexLink_upstream [LiftWorkBudget] (phase : PipelinePhase)
    (input output : Program) :
    ((declObligationsCexLink phase).buildBackLink input output).upstream =
      (@PipelinePhase.buildBackLink (declObligationsCexLink phase) ⟨0⟩ input output).upstream := by
  simp only [declObligationsCexLink, CexLift.RuntimeLink.upstream]

/-- The target map of the wiring `wpCexLink` does not depend on the share. -/
private theorem wpCexLink_upstream [LiftWorkBudget] (phase : PipelinePhase)
    (reserved : List Expression.Ident)
    (input output : Program) :
    ((wpCexLink phase reserved).buildBackLink input output).upstream =
      (@PipelinePhase.buildBackLink (wpCexLink phase reserved) ⟨0⟩ input output).upstream := by
  simp only [wpCexLink, CexLift.RuntimeLink.upstream]

/-- The target map of the wiring `ssaCexLink` does not depend on the share. -/
private theorem ssaCexLink_upstream [LiftWorkBudget] (phase : PipelinePhase)
    (moreFns : @Lambda.Factory CoreLParams)
    (input output : Program) :
    ((ssaCexLink phase moreFns).buildBackLink input output).upstream =
      (@PipelinePhase.buildBackLink (ssaCexLink phase moreFns) ⟨0⟩ input output).upstream := by
  simp only [ssaCexLink, CexLift.RuntimeLink.upstream]

/-- The target map of the wiring `initErasureCexLink` does not depend on the share. -/
private theorem initErasureCexLink_upstream [LiftWorkBudget] (phase : PipelinePhase)
    (input output : Program) :
    ((initErasureCexLink phase).buildBackLink input output).upstream =
      (@PipelinePhase.buildBackLink (initErasureCexLink phase) ⟨0⟩ input output).upstream := by
  simp only [initErasureCexLink, CexLift.RuntimeLink.upstream]

/-- The target map of the wiring `symExecCexLink` does not depend on the share. -/
private theorem symExecCexLink_upstream [LiftWorkBudget] (options : VerifyOptions)
    (moreFns : @Lambda.Factory CoreLParams) (policy : Option SymExec.MergePolicy)
    (input output : Program) :
    ((symExecCexLink options moreFns policy).buildBackLink input output).upstream =
      (@PipelinePhase.buildBackLink (symExecCexLink options moreFns policy) ⟨0⟩ input
        output).upstream := by
  simp only [symExecCexLink, CexLift.RuntimeLink.upstream]

/-- The target map of the wiring `filterProceduresCexLink` does not depend on the share. -/
private theorem filterProceduresCexLink_upstream [LiftWorkBudget] (phase : PipelinePhase)
    (input output : Program) :
    ((filterProceduresCexLink phase).buildBackLink input output).upstream =
      (@PipelinePhase.buildBackLink (filterProceduresCexLink phase) ⟨0⟩ input output).upstream := by
  simp only [filterProceduresCexLink, exactCexLinkT, CexLift.RuntimeLink.upstream]

/-- The target map of the wiring `termCheckCexLink` does not depend on the share. -/
private theorem termCheckCexLink_upstream [LiftWorkBudget] (phase : PipelinePhase)
    (input output : Program) :
    ((termCheckCexLink phase).buildBackLink input output).upstream =
      (@PipelinePhase.buildBackLink (termCheckCexLink phase) ⟨0⟩ input output).upstream := by
  simp only [termCheckCexLink, exactCexLinkT, CexLift.RuntimeLink.upstream]

/-- The target map of the wiring `nondetElimCexLink` does not depend on the share. -/
private theorem nondetElimCexLink_upstream [LiftWorkBudget] (phase : PipelinePhase)
    (input output : Program) :
    ((nondetElimCexLink phase).buildBackLink input output).upstream =
      (@PipelinePhase.buildBackLink (nondetElimCexLink phase) ⟨0⟩ input output).upstream := by
  simp only [nondetElimCexLink, CexLift.RuntimeLink.upstream]

/-- Every level of a run whose phases are each wired by a link valid at every unit pair under
    every share, with a target map that does not depend on the share (as `withDirectCexLink`'s
    and `passiveVCGenLink`'s are), is valid for every target. -/
private theorem levelsOKT_ofAny [LiftWorkBudget] (π : String → Option Procedure)
    (last : List Statement) (target : Target) (procName0 : Option String)
    (qs : List PipelinePhase)
    (hup : ∀ q ∈ qs, ∀ input output, (q.buildBackLink input output).upstream =
      (@PipelinePhase.buildBackLink q ⟨0⟩ input output).upstream)
    (hall : ∀ q ∈ qs, ∀ (w : LiftWorkBudget) input output a b,
      LinkPreservesAt π ((@PipelinePhase.buildBackLink q w input output).withPrograms
        input output) a b) :
    ∀ (records : List PhaseRecord), records.map (·.phase) = qs →
      LevelsOKT π last target procName0 (records.map (·.link)) := by
  induction qs with
  | nil => intro records h; cases records with
    | nil => trivial
    | cons _ _ => nomatch h
  | cons q qs ih =>
    intro records h
    cases records with
    | nil => nomatch h
    | cons r rs =>
      simp only [List.map_cons, List.cons.injEq] at h
      exact ⟨levelOKT_of_any h.1 (hup q (List.mem_cons_self ..)) (hall q (List.mem_cons_self ..))
          _ _ _ _,
        ih (fun q hq => hup q (List.mem_cons_of_mem _ hq))
          (fun q hq => hall q (List.mem_cons_of_mem _ hq)) rs h.2⟩

/-- The wiring of `headOnlyCexLink` is valid at every unit pair: its link is the carrying link
    of the VC-generation tail with the identity seed. -/
private theorem headOnlyCexLink_linkPreservesAt [LiftWorkBudget] (phase : PipelinePhase)
    (π : String → Option Procedure) (input output : Program) (a b : List Statement) :
    LinkPreservesAt π (((headOnlyCexLink phase).buildBackLink input output).withPrograms
      input output) a b :=
  cel_lpId fun t _ => vcTailBuild_preserves _ _ _ (fun _ _ _ _ h => h) π t t _

/-- Extending a factory for replay keeps it well formed (`FactoryOK`). -/
private theorem extendReplayFactory_ok (fs : List (Lambda.LFunc CoreLParams)) :
    ∀ {F : @Lambda.Factory CoreLParams}, FactoryOK F → FactoryOK (extendReplayFactory fs F) := by
  induction fs with
  | nil => exact id
  | cons f fs ih =>
    intro F hF
    apply ih
    dsimp only
    split
    · rename_i hok
      have hmem : ∀ g, g ∈ (F.pushIfNew f).toArray → g ∈ F.toArray ∨ g = f := by
        grind [Lambda.FactoryG.pushIfNew, Lambda.FactoryG.push]
      obtain ⟨hc, he, h1, h2, h3, h4, h5, h6, h7⟩ := hok
      refine ⟨⟨fun g hg => ?_⟩, fun g hg hcg => ?_⟩ <;> rcases hmem g hg with h | rfl
      · exact hF.1.lfuncs_wf g h
      · exact {
          arg_nodup := h1, typeArgs_nodup := h2, inputs_typevars_in_typeArgs := h3,
          output_typevars_in_typeArgs := h4, body_freevars := h5, precond_freevars := h6,
          constr_no_eval := by simp [hc], typeArgs_no_gen_prefix := h7,
          concreteEval_argmatch := by simp [he], body_or_concreteEval := by simp [he],
          concreteEval_eraseMetadata := by simp [he], concreteEval_freeVars := by simp [he],
          shortCircuit_substFvars := by simp [he] }
      · exact hF.2 g h hcg
      · simp [hc] at hcg
    · exact hF

/-- Extending a factory with the functions of a well-formed factory `G` that it does not
    name keeps it well formed (`FactoryOK`). -/
private theorem append_factoryOK {G : @Lambda.Factory CoreLParams} (hG : FactoryOK G)
    {F : @Lambda.Factory CoreLParams} (hF : FactoryOK F) : FactoryOK (F.append G.toArray) := by
  unfold Lambda.FactoryG.append
  rw [← Array.foldl_toList]
  have hl : ∀ g ∈ G.toArray.toList, g ∈ G.toArray := fun _ h => Array.mem_toList_iff.mp h
  revert hl hF F
  generalize G.toArray.toList = l
  induction l with
  | nil => exact fun hF _ => hF
  | cons g l ih =>
    intro F hF hl
    refine ih ⟨⟨fun f hf => ?_⟩, fun f hf hcf => ?_⟩ fun x hx => hl x (.tail _ hx) <;>
      rcases Lambda.FactoryG.mem_pushIfNew hf with h | rfl
    · exact hF.1.lfuncs_wf f h
    · exact hG.1.lfuncs_wf f (hl f (.head _))
    · exact hF.2 f h hcf
    · exact hG.2 f (hl f (.head _)) hcf

/-- The factory of a CFG rerun (`cfgReplayFactory`) is well formed (`FactoryOK`) when the
    incoming one is. -/
theorem cfgReplayFactory_ok (fns : Thunk (List (Lambda.LFunc CoreLParams)))
    {F : @Lambda.Factory CoreLParams} (hF : FactoryOK F) : FactoryOK (cfgReplayFactory fns F) :=
  append_factoryOK ⟨Factory_wf, Factory_constrsNotBool⟩ (extendReplayFactory_ok _ hF)

/-- Replacing the head's factory by a well-formedness-preserving map keeps every slice of
    the outcome well formed. -/
private theorem withHeadFactory_wf {g : @Lambda.Factory CoreLParams → @Lambda.Factory CoreLParams}
    (hg : ∀ F, FactoryOK F → FactoryOK (g F)) (o : BackLinkOutcome Expression Command)
    (hwf : ∀ x ∈ o.chain, CexWF x) : ∀ x ∈ (withHeadFactory g o).chain, CexWF x := by
  have hcfg : ∀ {F} (c : IConfig Expression Command), FactoryOK F → CfgWF c →
      CfgWF (cfgWithFactory F c) := fun c hF => by
    induction c <;> simp_all [cfgWithFactory, CfgWF, EnvWF]
  have hset : ∀ h : CexA Expression Command, CexWF h →
      CexWF { h with cfg := cfgWithFactory (g h.cfg.getEnv.factory) h.cfg } := fun h hh =>
    hcfg _ (hg _ (CfgWF.getEnv hh).1) hh
  rcases o with ⟨_ | ⟨h, rest⟩, _ | ⟨c, f⟩⟩ <;>
    simp_all [withHeadFactory, CexLift.Outcome.chain, CexWF]

/-- The link at the top of the segment from `genOpaqueTypeParams` to `simplify` lifts an outcome
    valid for a target to one valid for the same target, for any forward map, whichever
    procedures' units `unch` reports unchanged and whichever functions `fns` extend the factory. -/
private theorem segmentTopBuild_preserves [LiftWorkBudget] (unch : String → Bool)
    (fns : Thunk (List (Lambda.LFunc CoreLParams))) (name : String)
    (π : String → Option Procedure) (t : Target) (n : Option String)
    (T : List Statement → Option (List Statement)) :
    BackLinkPreservesT π t t T (segmentTopBuild unch fns name t n π) := by
  have hU := unchangedLabelBuild_preserves unch name π t n T
  cases t with
  | assert a =>
    intro st st' hT o hvalid
    simp only [segmentTopBuild]
    split
    · exact hU st st' hT o hvalid
    · exact directAssertionBackLink_valid_of_wf _ _ name _ _
        (withHeadFactory_wf (fun _ hF =>
          have hA := append_factoryOK ⟨Factory_wf, Factory_constrsNotBool⟩
            (extendReplayFactory_ok _ hF)
          ⟨extendDataLits_wf hA.1, extendDataLits_constrsNotBool hA.2⟩) o hvalid.2.2)
  | _ => exact hU

/-- The wiring at the top of the segment is valid at every unit pair. -/
private theorem segmentTopCexLink_linkPreservesAt [LiftWorkBudget] (phase : PipelinePhase)
    (π : String → Option Procedure) (input output : Program) (a b : List Statement) :
    LinkPreservesAt π (((segmentTopCexLink phase).buildBackLink input output).withPrograms
      input output) a b := cel_lpRw fun t n => segmentTopBuild_preserves _ _ _ π t n _

/-- The insertion wiring with a rewrite that reads the input's obligations grouped by label is
    valid at every pair, for any such rewrite that only maps an assertion to a target that is
    not an assertion or leaves it unchanged. -/
private theorem insCexLinkIn_linkPreservesAt [LiftWorkBudget] (phase : PipelinePhase)
    (ext : String → Bool)
    (upstream : Thunk (Std.HashMap String (Array (AssertId Expression))) → Program → Program →
      Target → Option String → Target)
    (hup : ∀ ids input output t n, upstream ids input output t n = t ∨
      ∀ a, upstream ids input output t n ≠ .assert a)
    (π : String → Option Procedure) (input output : Program) (a b : List Statement) :
    LinkPreservesAt π (((insCexLinkIn phase ext upstream).buildBackLink input output).withPrograms
      input output) a b := cel_lpRw fun t n => by
  rw [insBuildWith_eq]
  exact (hup _ _ _ t n).elim (fun h => h.symm ▸ insBuild_preserves _ _ π t _)
    (fun h => insBuild_nonAssert_preserves _ _ π t _ h _)

/-- `precondElim`'s rewrite maps an assertion to itself or to a point check. -/
private theorem precondElimUpstreamTarget_cases (input output : Program) (t : Target)
    (n : Option String) :
    precondElimUpstreamTarget input output t n = t ∨
      ∀ a, precondElimUpstreamTarget input output t n ≠ .assert a := by
  unfold precondElimUpstreamTarget
  grind

/-- Keeping the input's obligations, grouped by label, keeps a rewrite that maps a target to
    itself or to a target that is not an assertion. -/
private theorem keepInputOblsIn_cases
    (ids : Thunk (Std.HashMap String (Array (AssertId Expression))))
    (u : Target → Option String → Target)
    (hu : ∀ t n, u t n = t ∨ ∀ a, u t n ≠ .assert a) (t : Target) (n : Option String) :
    keepInputOblsIn ids u t n = t ∨ ∀ a, keepInputOblsIn ids u t n ≠ .assert a := by
  unfold keepInputOblsIn
  split
  · split
    · exact .inl rfl
    · exact hu _ n
  · exact hu _ n

/-- `insertLoopInvariantAsserts`' rewrite maps an assertion to itself or to a loop VC. -/
private theorem insertLoopInvUpstreamTarget_cases (input output : Program) (t : Target)
    (n : Option String) :
    insertLoopInvUpstreamTarget input output t n = t ∨
      ∀ a, insertLoopInvUpstreamTarget input output t n ≠ .assert a := by
  unfold insertLoopInvUpstreamTarget
  grind

/-- The `precondElim` wiring is valid at every unit pair. -/
private theorem precondElimCexLink_linkPreservesAt [LiftWorkBudget] (phase : PipelinePhase)
    (π : String → Option Procedure) (input output : Program) (a b : List Statement) :
    LinkPreservesAt π (((precondElimCexLink phase).buildBackLink input output).withPrograms
      input output) a b :=
  insCexLinkIn_linkPreservesAt phase _ _
    (fun ids input output t n => keepInputOblsIn_cases ids _
      (precondElimUpstreamTarget_cases input output) t n)
    π input output a b

/-- The `insertLoopInvariantAsserts` wiring is valid at every unit pair. -/
private theorem insertLoopInvCexLink_linkPreservesAt [LiftWorkBudget] (phase : PipelinePhase)
    (π : String → Option Procedure) (input output : Program) (a b : List Statement) :
    LinkPreservesAt π (((insertLoopInvCexLink phase).buildBackLink input output).withPrograms
      input output) a b := insCexLinkIn_linkPreservesAt phase _ _
    (fun ids input output t n => keepInputOblsIn_cases ids _
      (insertLoopInvUpstreamTarget_cases input output) t n) π input output a b

/-- The WP wiring is valid at every unit pair. -/
private theorem wpCexLink_linkPreservesAt [LiftWorkBudget] (phase : PipelinePhase)
    (reserved : List Expression.Ident) (π : String → Option Procedure) (input output : Program)
    (a b : List Statement) :
    LinkPreservesAt π (((wpCexLink phase reserved).buildBackLink input output).withPrograms
      input output) a b :=
  cel_lpRw fun t _ => vcTailBuild_preserves _ _ _ (fun _ => wpSeedHead_wf _) π t _ _

/-- The declaration phase's target rewrite is the identity at an assertion that is not the
    obligation of a lemma. -/
private theorem wpUpstreamT_assert_of_not_lemma (input output : Program)
    (a : AssertId Expression) (n : Option String)
    (h : wpLemmaCheck? input output a = none) :
    wpUpstreamT input output (.assert a) n = .assert a := by
  simp only [wpUpstreamT, h]

/-- The declaration-phase wiring is valid at every unit pair. -/
private theorem declObligationsCexLink_linkPreservesAt [LiftWorkBudget] (phase : PipelinePhase)
    (π : String → Option Procedure) (input output : Program) (a b : List Statement) :
    LinkPreservesAt π (((declObligationsCexLink phase).buildBackLink input output).withPrograms
      input output) a b := cel_lpRw fun t n => by
  rcases t with tgt | _ | _ | _
  · cases hl : wpLemmaCheck? input output tgt with
    | some id =>
      simp only [wpUpstreamT, hl, unchangedLabelBuild, unchangedUnitTargetLink,
        exactTransportTargetLink]
      exact directTargetBackLink_preserves _ _ _ _ _
    | none =>
      rw [wpUpstreamT_assert_of_not_lemma input output tgt n hl]
      exact unchangedLabelBuild_preserves _ _ π _ n _
  all_goals exact unchangedLabelBuild_preserves _ _ π _ n _

/-- The outcome prepared for the passive VC phase's input keeps every slice well-formed: its
    seeded store keeps only closed values (`closedPart`). -/
private theorem passiveSeedHead_wf
    (units : Thunk (List (Statements × Procedure × Thunk (Option PassiveVC.SeedPlan))))
    (a : Imperative.AssertId Expression) (st : Statements)
    (o : BackLinkOutcome Expression Command) (w : Nat) (hwf : ∀ x ∈ o.chain, CexWF x) :
    ∀ x ∈ (passiveSeedHead units a st o w).1.chain, CexWF x := by
  unfold passiveSeedHead
  dsimp only
  repeat' split
  all_goals first
    | exact hwf
    | (refine seedHead_wf _ (fun _ _ => ?_) _ hwf; exact closedPart_closed _)

/-- The passive VC wiring is valid at every unit pair. -/
private theorem passiveVCCexLink_linkPreservesAt [LiftWorkBudget] (phase : PipelinePhase)
    (reserved : List String) (π : String → Option Procedure) (input output : Program)
    (a b : List Statement) :
    LinkPreservesAt π (((passiveVCCexLink phase reserved).buildBackLink input output).withPrograms
      input output) a b := by
  show LinkPreservesAt π ((passiveVCBuild phase.phase.name reserved input output).withPrograms
    input output) a b
  exact cel_lpRw fun t _ => vcTailBuild_preserves _ _ _ (passiveSeedHead_wf _) π t _ _

/-- The outcome with the model put in its head's store (`passiveModelHead`) keeps every slice
    well-formed: the store keeps only closed values (`closedPart`). -/
private theorem passiveModelHead_wf (a : Imperative.AssertId Expression) (st : Statements)
    (o : BackLinkOutcome Expression Command) (w : Nat) (hwf : ∀ x ∈ o.chain, CexWF x) :
    ∀ x ∈ (passiveModelHead a st o w).1.chain, CexWF x := by
  unfold passiveModelHead
  dsimp only
  repeat' split
  all_goals first
    | exact hwf
    | (refine seedHead_wf _ (fun _ _ => ?_) _ hwf; exact closedPart_closed _)

/-- The wiring of the phase after the passive VC phase (`passiveModelCexLink`) is valid at
    every unit pair: its link is the carrying link of the VC-generation tail. -/
private theorem passiveModelCexLink_linkPreservesAt [LiftWorkBudget] (phase : PipelinePhase)
    (π : String → Option Procedure) (input output : Program) (a b : List Statement) :
    LinkPreservesAt π (((passiveModelCexLink phase).buildBackLink input output).withPrograms
      input output) a b :=
  cel_lpId fun t _ => vcTailBuild_preserves _ _ _ passiveModelHead_wf π t t _

/-- The target map of the passive VC wiring does not depend on the share. -/
private theorem passiveVCCexLink_upstream [LiftWorkBudget] (phase : PipelinePhase)
    (reserved : List String) (input output : Program) :
    ((passiveVCCexLink phase reserved).buildBackLink input output).upstream =
      (@PipelinePhase.buildBackLink (passiveVCCexLink phase reserved) ⟨0⟩ input
        output).upstream := by
  simp only [passiveVCCexLink, passiveVCBuild, CexLift.RuntimeLink.upstream]

/-- The target map of the wiring `passiveModelCexLink` does not depend on the share. -/
private theorem passiveModelCexLink_upstream [LiftWorkBudget] (phase : PipelinePhase)
    (input output : Program) :
    ((passiveModelCexLink phase).buildBackLink input output).upstream =
      (@PipelinePhase.buildBackLink (passiveModelCexLink phase) ⟨0⟩ input output).upstream := by
  simp only [passiveModelCexLink, CexLift.RuntimeLink.upstream]

/-- The SSA wiring is valid at every unit pair. -/
private theorem ssaCexLink_linkPreservesAt [LiftWorkBudget] (phase : PipelinePhase)
    (moreFns : @Lambda.Factory CoreLParams) (π : String → Option Procedure) (input output : Program)
    (a b : List Statement) :
    LinkPreservesAt π (((ssaCexLink phase moreFns).buildBackLink input output).withPrograms
      input output) a b :=
  cel_lpRw fun t _ => vcTailBuild_preserves _ _ _ (ssaSeedHead_wf _) π t _ _

/-- The `init`-erasure wiring is valid at every unit pair. -/
private theorem initErasureCexLink_linkPreservesAt [LiftWorkBudget] (phase : PipelinePhase)
    (π : String → Option Procedure) (input output : Program) (a b : List Statement) :
    LinkPreservesAt π (((initErasureCexLink phase).buildBackLink input output).withPrograms
      input output) a b := cel_lpId fun t _ =>
  vcTailBuild_preserves _ _ _ (fun _ st o => initErasureSeedHead_wf _ st o) π t t _

/-- The loop-elimination wiring is valid at every unit pair. -/
private theorem loopElimCexLink_linkPreservesAt [LiftWorkBudget] (phase : PipelinePhase)
    (π : String → Option Procedure)
    (input output : Program) (a b : List Statement) :
    LinkPreservesAt π (((loopElimCexLink phase).buildBackLink input output).withPrograms
      input output) a b := cel_lpId fun t _ => by
  cases t <;> solve_by_elim [backLinkPreservesT_assert, loopElimBackLink_preserves,
    directTargetBackLink_preserves]

/-- `callElimBuild`, with assertion targets rewritten upstream by `callElimUpstreamTarget` (other
    targets unchanged), is per-level preserving along any forward map `T`
    (`TargetedBackLinkPreserves`): for every target `t`, the link built at the rewritten target
    lifts an outcome valid for `t` at the output unit to one valid for the rewritten target at
    the input unit. -/
private theorem callElimBuild_targetedPreserves [LiftWorkBudget] (π : String → Option Procedure)
    (origins : List CallElim.CallOrigin) (T : List Statement → Option (List Statement)) :
    TargetedBackLinkPreserves π T
      { build := callElimBuild π origins
        upstream := Target.mapAssert (callElimUpstreamTarget origins) } := by
  intro t
  cases t with
  | assert a => exact callElimBackLink_targetedPreserves π origins T (.assert a)
  | _ => exact cel_unchAny π _ _ T

/-- `callElimBuild`, with assertion targets rewritten upstream by `callElimUpstreamTarget` except
    the obligations of the phase's input (`keepInputOblsIn`), which keep their id, is per-level
    preserving along any forward map `T`: at a kept assertion the link is built at the assertion
    itself, whose sliced lift is valid for it. -/
private theorem callElimBuild_keep_targetedPreserves [LiftWorkBudget]
    (π : String → Option Procedure)
    (origins : List CallElim.CallOrigin)
    (ids : Thunk (Std.HashMap String (Array (AssertId Expression)))) (n : Option String)
    (T : List Statement → Option (List Statement)) :
    TargetedBackLinkPreserves π T
      { build := callElimBuild π origins
        upstream := fun t => keepInputOblsIn ids
          (fun t _ => Target.mapAssert (callElimUpstreamTarget origins) t) t n } := by
  intro t
  have h := callElimBuild_targetedPreserves π origins T t
  cases t with
  | assert a =>
    simp only [keepInputOblsIn] at h ⊢
    split
    · exact plainOrSlicedLink_preserves_of π _ _ _ _ _ (fun st o hwf => CexLift.valid_mapReason
        (slicedChainOutcome_valid π _ st _ _ _ (fun _ => dropFreshEnv_wf _)
          (callElimSlice_wf π _ _) (fun c _ => uncallElimConfig_wf _ c) o hwf) _)
        (fun _ _ => rfl) T
    · exact h
  | _ => exact h

/-- The target map of the call-elimination wiring does not depend on the share. -/
private theorem callElimCexLink_upstream [LiftWorkBudget] (phase : PipelinePhase)
    (input output : Program) :
    ((callElimCexLink phase).buildBackLink input output).upstream =
      (@PipelinePhase.buildBackLink (callElimCexLink phase) ⟨0⟩ input output).upstream := by
  dsimp only [callElimCexLink]
  split <;> simp only [CexLift.RuntimeLink.upstream]

/-- The call-elimination wiring is valid at every unit pair. -/
private theorem callElimCexLink_linkPreservesAt [LiftWorkBudget] (phase : PipelinePhase)
    (π : String → Option Procedure)
    (input output : Program) (a b : List Statement) :
    LinkPreservesAt π (((callElimCexLink phase).buildBackLink input output).withPrograms
      input output) a b := by
  simp only [callElimCexLink]
  split
  · exact (linkPreservesAt_withPrograms ..).2 (linkPreservesAt_of_any
      (fun T n => callElimBuild_keep_targetedPreserves π _ _ n T) a b)
  · exact cel_lpId fun t _ => directTargetBackLink_preserves π _ t t _

/-- An exact target link whose certificate covers every non-empty unit step preserves every target
    at itself. -/
private theorem cel_exT [LiftWorkBudget] (π : String → Option Procedure) (name : String)
    {T : List Statement → Option (List Statement)}
    (cert : ExactCert T (genuineFeasible π) (genuineFeasible π))
    (hp : ∀ tgt, BackLinkPreserves π tgt T (exactBackLink name cert)) {a b : List Statement}
    (hT : ∀ st st', unitStep a b st = some st' → st ≠ [] → T st = some st') (t : Target) :
    BackLinkPreservesT π t t (unitStep a b) (exactTargetBackLink π name cert t) := by
  cases t with
  | assert tgt =>
    exact backLinkPreservesT_assert (orElseIfEmpty_preserves π tgt
      (guardEmptyUnit_preserves_of_nonempty (hp tgt) hT)
      (directAssertionBackLink_preserves π tgt _ _))
  | _ => exact exactCheckedTargetLink_preserves_of_nonempty π name cert _ _ hT

/-- An identity-certificate wiring with a certificate over targets (`exactCexLinkT`,
    `T = fun st => some st`) is valid at a pair whose non-empty input unit is unchanged, for a
    target rewrite that maps every target to itself. -/
private theorem exactCexLinkT_id_linkPreservesAt [LiftWorkBudget] (phase : PipelinePhase)
    (name : String)
    (cert : (π : String → Option Procedure) →
      ExactCert (fun st => some st) (genuineFeasible π) (genuineFeasible π))
    (certT : (π : String → Option Procedure) →
      ExactCert (fun st => some st) (genuineFeasibleT π) (genuineFeasibleT π))
    (hp : ∀ π tgt, BackLinkPreserves π tgt (fun st => some st) (exactBackLink name (cert π)))
    (htgt : ∀ π, (certT π).backTarget = id)
    (upstream : Program → Program → Target → Option String → Target)
    (hup : ∀ input output t n, upstream input output t n = t)
    (π : String → Option Procedure) (input output : Program) {a b : List Statement}
    (hab : a ≠ [] → b = a) :
    LinkPreservesAt π (((exactCexLinkT phase name cert certT upstream).buildBackLink input
      output).withPrograms input output) a b := cel_lpRw fun t n => by
  rw [hup]
  exact exactTransportTargetLink_preserves_of_nonempty π _ (cert π) (certT π) (hp π) (htgt π)
    (by grind [unitStep_eq_some]) t

/-- The wiring of every phase of the passive VC order after type checking
    (`passiveVCGenLink`) is valid at every unit pair. -/
private theorem passiveVCGenLink_linkPreservesAt [LiftWorkBudget]
    (moreFns : @Lambda.Factory CoreLParams)
    (phase : PipelinePhase) (π : String → Option Procedure) (input output : Program)
    (a b : List Statement) :
    LinkPreservesAt π (((passiveVCGenLink moreFns phase).buildBackLink input output).withPrograms
      input output) a b := by
  -- Case on each condition without simplifying it: `split` reduces the phase names the
  -- conditions compare, which exceeds the step budget.
  have ite_ok : ∀ {c : Prop} [Decidable c] {x y : PipelinePhase},
      LinkPreservesAt π ((x.buildBackLink input output).withPrograms input output) a b →
      LinkPreservesAt π ((y.buildBackLink input output).withPrograms input output) a b →
      LinkPreservesAt π (((if c then x else y).buildBackLink input output).withPrograms
        input output) a b := by
    intro c _ x y hx hy
    by_cases h : c
    · rw [ite_eq_left h]; exact hx
    · rw [ite_eq_right h]; exact hy
  unfold passiveVCGenLink
  iterate 4 refine ite_ok (unchangedLabelCexLink_linkPreservesAt _ _ _ _ _ _) ?_
  refine ite_ok (segmentTopCexLink_linkPreservesAt _ _ _ _ _ _) ?_
  iterate 2 refine ite_ok (headOnlyCexLink_linkPreservesAt _ _ _ _ _ _) ?_
  refine ite_ok (callElimCexLink_linkPreservesAt _ _ _ _ _ _) ?_
  refine ite_ok (precondElimCexLink_linkPreservesAt _ _ _ _ _ _) ?_
  refine ite_ok (insertLoopInvCexLink_linkPreservesAt _ _ _ _ _ _) ?_
  refine ite_ok (loopElimCexLink_linkPreservesAt _ _ _ _ _ _) ?_
  refine ite_ok (declObligationsCexLink_linkPreservesAt _ _ _ _ _ _) ?_
  refine ite_ok (passiveVCCexLink_linkPreservesAt _ _ _ _ _ _ _) ?_
  refine ite_ok (passiveModelCexLink_linkPreservesAt _ _ _ _ _ _) ?_
  refine ite_ok (headOnlyCexLink_linkPreservesAt _ _ _ _ _ _) ?_
  exact withDirectCexLink_linkPreservesAt _ _ _ _ _ _

/-- The target map of every phase's wiring of the passive VC order after type checking
    (`passiveVCGenLink`) does not depend on the share. -/
private theorem passiveVCGenLink_upstream [LiftWorkBudget] (moreFns : @Lambda.Factory CoreLParams)
    (phase : PipelinePhase) (input output : Program) :
    ((passiveVCGenLink moreFns phase).buildBackLink input output).upstream =
      (@PipelinePhase.buildBackLink (passiveVCGenLink moreFns phase) ⟨0⟩ input
        output).upstream := by
  -- As in `passiveVCGenLink_linkPreservesAt`: case on each condition without simplifying it.
  have ite_ok : ∀ {c : Prop} [Decidable c] {x y : PipelinePhase},
      (x.buildBackLink input output).upstream =
        (@PipelinePhase.buildBackLink x ⟨0⟩ input output).upstream →
      (y.buildBackLink input output).upstream =
        (@PipelinePhase.buildBackLink y ⟨0⟩ input output).upstream →
      ((if c then x else y).buildBackLink input output).upstream =
        (@PipelinePhase.buildBackLink (if c then x else y) ⟨0⟩ input output).upstream := by
    intro c _ x y hx hy
    by_cases h : c
    · rw [ite_eq_left h]; exact hx
    · rw [ite_eq_right h]; exact hy
  unfold passiveVCGenLink
  iterate 4 refine ite_ok (unchangedLabelCexLink_upstream _ _ _) ?_
  refine ite_ok (segmentTopCexLink_upstream _ _ _) ?_
  iterate 2 refine ite_ok (headOnlyCexLink_upstream _ _ _) ?_
  refine ite_ok (callElimCexLink_upstream _ _ _) ?_
  refine ite_ok (precondElimCexLink_upstream _ _ _) ?_
  refine ite_ok (insertLoopInvCexLink_upstream _ _ _) ?_
  refine ite_ok (loopElimCexLink_upstream _ _ _) ?_
  refine ite_ok (declObligationsCexLink_upstream _ _ _) ?_
  refine ite_ok (passiveVCCexLink_upstream _ _ _ _) ?_
  refine ite_ok (passiveModelCexLink_upstream _ _ _) ?_
  refine ite_ok (headOnlyCexLink_upstream _ _ _) ?_
  exact withDirectCexLink_upstream _ _ _

/-- The `filterProcedures` wiring is valid at every unit pair whose non-empty input unit
    is unchanged. -/
private theorem filterProceduresCexLink_linkPreservesAt [LiftWorkBudget] (phase : PipelinePhase)
    (π : String → Option Procedure) (input output : Program) {a b : List Statement}
    (hab : a ≠ [] → b = a) :
    LinkPreservesAt π (((filterProceduresCexLink phase).buildBackLink input output).withPrograms
      input output) a b := exactCexLinkT_id_linkPreservesAt phase _ _ _
    filterProceduresBackLink_preserves (fun _ => rfl) _ (fun _ _ _ _ => rfl) π input output hab

/-- The `termCheck` wiring is valid at every unit pair whose non-empty input unit is
    unchanged. -/
private theorem termCheckCexLink_linkPreservesAt [LiftWorkBudget] (phase : PipelinePhase)
    (π : String → Option Procedure) (input output : Program) {a b : List Statement}
    (hab : a ≠ [] → b = a) :
    LinkPreservesAt π (((termCheckCexLink phase).buildBackLink input output).withPrograms
      input output) a b := exactCexLinkT_id_linkPreservesAt phase _ _ _
    termCheckBackLink_preserves (fun _ => rfl) _ (fun _ _ _ _ => rfl) π input output hab

/-- The `nondetElim` wiring is valid at every unit pair whose non-empty input unit is
    mapped by `Block.nondetElim`. -/
private theorem nondetElimCexLink_linkPreservesAt [LiftWorkBudget] (phase : PipelinePhase)
    (π : String → Option Procedure) (input output : Program) {a b : List Statement}
    (hab : a ≠ [] →
      b = Block.nondetElim a 0 (NondetElim.chosenPrefix input)) :
    LinkPreservesAt π (((nondetElimCexLink phase).buildBackLink input output).withPrograms
      input output) a b := nondetElimCexLink_build phase input output ▸
  cel_lpRw fun t _ => cel_exT π _ _ (fun tgt => nondetElimExactBackLink_preserves π tgt _ _)
    (by grind [unitStep_eq_some, nondetElimUnit]) t

end LinkValidity

/-- The filter wiring is valid for a target at a pair its identity certificate relates,
    and at any pair for a declaration check. -/
theorem filterProceduresCexLink_linkPreservesAtT [LiftWorkBudget] (phase : PipelinePhase)
    (π : String → Option Procedure) (input output : Program) (t : Target) (n : Option String)
    {a b : List Statement} (hab : (∀ id, t ≠ .declCheck id) → a ≠ [] → b = a) :
    LinkPreservesAtT π (((filterProceduresCexLink phase).buildBackLink input output).withPrograms
      input output) t n a b := by
  rcases t with _ | _ | _ | id
  iterate 3 exact filterProceduresCexLink_linkPreservesAt phase π input output (hab nofun) n _
  exact directTargetBackLink_preserves π _ _ _ _

/-- The `termCheck` wiring is valid for a target at a pair its identity certificate
    relates, and at any pair for a target it rewrites into a declaration check. -/
theorem termCheckCexLink_linkPreservesAtT [LiftWorkBudget] (phase : PipelinePhase)
    (π : String → Option Procedure) (input output : Program) (t : Target) (n : Option String)
    {a b : List Statement} (hab : (∀ id, t ≠ .declCheck id) → a ≠ [] → b = a) :
    LinkPreservesAtT π (((termCheckCexLink phase).buildBackLink input output).withPrograms
      input output) t n a b := by
  rcases hup : termCheckUpstreamTarget input output t n with _ | _ | _ | id
  all_goals first
    | (simp only [CexLift.LinkPreservesAtT, CexLift.RuntimeLink.toTargeted, termCheckCexLink,
        exactCexLinkT, RuntimeBackLink.withPrograms, hup]
       exact directTargetBackLink_preserves π _ _ _ _)
    | refine termCheckCexLink_linkPreservesAt phase π input output (hab ?_) n _
  all_goals
    rintro id rfl
    simp [termCheckUpstreamTarget] at hup

/-- The `nondetElim` wiring is valid for a target at a pair its certificate relates, and at
    any pair for a declaration check. -/
theorem nondetElimCexLink_linkPreservesAtT [LiftWorkBudget] (phase : PipelinePhase)
    (π : String → Option Procedure) (input output : Program) (t : Target) (n : Option String)
    {a b : List Statement}
    (hab : (∀ id, t ≠ .declCheck id) → a ≠ [] →
      b = Block.nondetElim a 0 (NondetElim.chosenPrefix input)) :
    LinkPreservesAtT π (((nondetElimCexLink phase).buildBackLink input output).withPrograms
      input output) t n a b := by
  rcases t with _ | _ | _ | id
  iterate 3 exact nondetElimCexLink_linkPreservesAt phase π input output (hab nofun) n _
  exact directTargetBackLink_preserves π _ _ _ _

/-- The phases between the transform phases and symbolic evaluation, as the production
    pipeline wires them. -/
private theorem preSymbolicEval_wired [LiftWorkBudget] :
    preSymbolicEvalPipelinePhases.map (fun phase =>
        if phase.phase.name == NondetElim.nondetElimPipelinePhase.phase.name then
          nondetElimCexLink phase
        else if phase.phase.name == genOpaqueTypeParamsPipelinePhase.phase.name then
          segmentTopCexLink phase
        else if phase.phase.name == monomorphizeFunctionsPipelinePhase.phase.name then
          segmentInnerCexLink phase
        else if phase.phase.name == simplifyPhase.phase.name then segmentInnerCexLink phase
        else withDirectCexLink phase) =
    [segmentTopCexLink genOpaqueTypeParamsPipelinePhase,
     segmentInnerCexLink monomorphizeFunctionsPipelinePhase,
     segmentInnerCexLink simplifyPhase,
     nondetElimCexLink NondetElim.nondetElimPipelinePhase] := by
  simp [preSymbolicEvalPipelinePhases, NondetElim.nondetElimPipelinePhase,
    genOpaqueTypeParamsPipelinePhase, monomorphizeFunctionsPipelinePhase, simplifyPhase,
    modelPreservingPipelinePhase]

/-- The phases of `--vcgen wp`, as the production pipeline wires them. -/
private theorem wpVCGen_wired [LiftWorkBudget] (options : VerifyOptions)
    (moreFns : @Lambda.Factory CoreLParams) :
    (wpVCGenPhases options moreFns).map (wpVCGenLink moreFns) =
    [declObligationsCexLink (declObligationsPipelinePhase options moreFns),
     wpCexLink (wpPipelinePhase moreFns) (wpReserved moreFns),
     ssaCexLink (ssaPipelinePhase moreFns) moreFns,
     initErasureCexLink (wpRewriteLoopPipelinePhase moreFns)] := by
  simp [wpVCGenPhases, wpVCGenLink, declObligationsPipelinePhase, wpPipelinePhase,
    ssaPipelinePhase, wpRewriteLoopPipelinePhase, modelPreservingPipelinePhase]

/-- A filter level is valid for the lifted target when the filter keeps every procedure of
    a name it keeps. -/
private theorem level_filter [LiftWorkBudget] (π : String → Option Procedure) (r next : PhaseRecord)
    (procs : List String) (rnf : Bool)
    (hr : r.phase = filterProceduresCexLink (filterProceduresPipelinePhase procs rnf))
    (hkeep : ∀ m, r.output.hasProc m = true →
      r.output.decls.filter (Decl.isProcNamed m) = r.input.decls.filter (Decl.isProcNamed m))
    (hchain : r.output = next.input) (hn : next.KeepsDeclCheck)
    (hsu : ∀ b su up, next.phase.buildBackLink next.input next.output = .linked b su up →
      ∀ t n, su t n = [])
    (rest : List RuntimeBackLink) (target : Target) (procName0 : Option String)
    (last : List Statement) :
    LinkPreservesAtT π r.link (runtimeState target procName0 (next.link :: rest)).1
      (runtimeState target procName0 (next.link :: rest)).2
      ((runtimeUnits target procName0 (r.link :: next.link :: rest)).headD [])
      ((runtimeUnits target procName0 (next.link :: rest)).headD last) := by
  obtain ⟨build, su, up, hnext, hup⟩ := hn
  refine levelOKT_of_stable π r next id (fun m _ hO => ?_) (fun _ _ _ => rfl)
    (fun _ _ _ _ h => by rw [hr] at h; cases h) (PhaseRecord.sourceUnit_nil_of hr fun _ _ =>
      ⟨_, _, rfl⟩) (fun t n a b hab => ?_) hchain build su up hnext (hsu _ _ _ hnext) hup rest
    target procName0 last
  · simpa using findSome_unitNamed_eq_of_filter (hkeep m hO)
  · exact PhaseRecord.link_preservesAtT hr
      (filterProceduresCexLink_upstream _ _ _)
      (fun w => @filterProceduresCexLink_linkPreservesAtT w _ π _ _ t n _ _ hab)

/-- The `termCheck` level is valid for the lifted target. -/
private theorem level_termCheck [LiftWorkBudget] (π : String → Option Procedure)
    (r next : PhaseRecord)
    (hr : r.phase = termCheckCexLink termCheckPipelinePhase)
    (hP : termCheckPipelinePhase.Produces r.input r.output)
    (hchain : r.output = next.input) (hn : next.KeepsDeclCheck)
    (hsu : ∀ b su up, next.phase.buildBackLink next.input next.output = .linked b su up →
      ∀ t n, su t n = [])
    (rest : List RuntimeBackLink) (target : Target) (procName0 : Option String)
    (last : List Statement) :
    LinkPreservesAtT π r.link (runtimeState target procName0 (next.link :: rest)).1
      (runtimeState target procName0 (next.link :: rest)).2
      ((runtimeUnits target procName0 (r.link :: next.link :: rest)).headD [])
      ((runtimeUnits target procName0 (next.link :: rest)).headD last) := by
  obtain ⟨build, su, up, hnext, hup⟩ := hn
  refine levelOKT_of_stable π r next id (fun m _ _ => ?_) (fun _ _ _ => rfl)
    (fun _ _ _ _ h => by rw [hr] at h; cases h) (PhaseRecord.sourceUnit_nil_of hr fun _ _ =>
      ⟨_, _, rfl⟩) (fun t n a b hab => ?_) hchain build su up hnext (hsu _ _ _ hnext) hup rest
    target procName0 last
  · simpa using termCheckPhase_unitNamed hP m
  · exact PhaseRecord.link_preservesAtT hr
      (termCheckCexLink_upstream _ _ _)
      (fun w => @termCheckCexLink_linkPreservesAtT w _ π _ _ t n _ _ hab)

/-- The number the `nondetElim` back-link numbers the guards from, 0, gives every unit of a run's
    output from the unit of its input under the guard base of the input
    (`NondetElim.chosenPrefix`): the phase numbers the guards from 0. -/
private theorem nondetElimPhase_unitNamed_linkStart {p p' : Program}
    (hp : NondetElim.nondetElimPipelinePhase.Produces p p') (m : String) :
    p'.decls.findSome? (Decl.unitNamed m) =
      (p.decls.findSome? (Decl.unitNamed m)).map
        (Block.nondetElim · 0 (NondetElim.chosenPrefix p)) :=
  nondetElimPhase_unitNamed hp m
/-- The `nondetElim` level is valid for the lifted target. -/
private theorem level_nondetElim [LiftWorkBudget] (π : String → Option Procedure)
    (r next : PhaseRecord)
    (hr : r.phase = nondetElimCexLink NondetElim.nondetElimPipelinePhase)
    (hP : NondetElim.nondetElimPipelinePhase.Produces r.input r.output)
    (hchain : r.output = next.input) (hn : next.KeepsDeclCheck)
    (hsu : ∀ b su up, next.phase.buildBackLink next.input next.output = .linked b su up →
      ∀ t n, su t n = [])
    (rest : List RuntimeBackLink) (target : Target) (procName0 : Option String)
    (last : List Statement) :
    LinkPreservesAtT π r.link (runtimeState target procName0 (next.link :: rest)).1
      (runtimeState target procName0 (next.link :: rest)).2
      ((runtimeUnits target procName0 (r.link :: next.link :: rest)).headD [])
      ((runtimeUnits target procName0 (next.link :: rest)).headD last) := by
  obtain ⟨build, su, up, hnext, hup⟩ := hn
  refine levelOKT_of_stable π r next
    (Block.nondetElim · 0 (NondetElim.chosenPrefix r.input))
    (fun m _ _ => nondetElimPhase_unitNamed_linkStart hP m)
    (fun m hI hO => ?_) (fun _ _ _ _ h => by rw [hr] at h; cases h)
    (PhaseRecord.sourceUnit_nil_of hr fun _ _ => ⟨_, _, rfl⟩) (fun t n a b hab => ?_) hchain
    build su up hnext (hsu _ _ _ hnext) hup rest target procName0 last
  · simp [nondetElimPhase_hasProc hP, hI] at hO
  · exact PhaseRecord.link_preservesAtT hr
      (nondetElimCexLink_upstream _ _ _)
      (fun w => @nondetElimCexLink_linkPreservesAtT w _ π _ _ t n _ _ hab)

/-- The `nondetElim` level is valid for the lifted target when the next recorded phase is
    symbolic evaluation: the level lifts at the unit of the procedure symbolic evaluation's
    carrier names (`RuntimeBackLink.linkedRenaming`), which `nondetElim` maps to that
    procedure's unit in symbolic evaluation's input, or, for the obligation of a lemma, at the
    lemma's declaration check (`symbolicEvalLemmaCheck?`). -/
private theorem level_nondetElim_symbolicEval [LiftWorkBudget] (π : String → Option Procedure)
    (r next : PhaseRecord) (options : VerifyOptions) (moreFns : @Lambda.Factory CoreLParams)
    (hr : r.phase = nondetElimCexLink NondetElim.nondetElimPipelinePhase)
    (hP : NondetElim.nondetElimPipelinePhase.Produces r.input r.output)
    (hchain : r.output = next.input)
    (hn : next.phase = symbolicEvalCexLink (symbolicEvalPipelinePhase options moreFns))
    (rest : List RuntimeBackLink) (target : Target) (procName0 : Option String)
    (last : List Statement) :
    LinkPreservesAtT π r.link (runtimeState target procName0 (next.link :: rest)).1
      (runtimeState target procName0 (next.link :: rest)).2
      ((runtimeUnits target procName0 (r.link :: next.link :: rest)).headD [])
      ((runtimeUnits target procName0 (next.link :: rest)).headD last) := by
  refine PhaseRecord.link_preservesAtT hr
    (nondetElimCexLink_upstream _ _ _)
    (fun w => @nondetElimCexLink_linkPreservesAtT w _ π _ _ _ _ _ _ fun hnd hne => ?_)
  simp only [hn, hr, PhaseRecord.link, CexLift.RuntimeLink.buildWhere, symbolicEvalCexLink,
    nondetElimCexLink, RuntimeBackLink.withPrograms, CexLift.runtimeUnits, CexLift.runtimeState,
    List.headD_cons]
    at hnd hne ⊢
  generalize CexLift.runtimeState target procName0 rest = st at hnd hne ⊢
  obtain ⟨t1, s1⟩ := st
  generalize symbolicEvalLemmaCheck? _ _ _ t1 = c at hnd hne ⊢
  rcases c with _ | id
  case some => exact absurd rfl (hnd id)
  have hd1 : ∀ id, t1 ≠ .declCheck id := by
    rintro id rfl
    exact hnd id rfl
  simp only [← hchain] at hnd hne ⊢
  rw [sourceUnitFor_fst _ _ _ hd1, sourceUnitFor_snd _ _ hd1]
  exact sourceUnitFor_stable
    (Block.nondetElim · 0 (NondetElim.chosenPrefix r.input))
    (fun m _ _ => nondetElimPhase_unitNamed_linkStart hP m)
    (fun m hI hO => by simp [nondetElimPhase_hasProc hP, hI] at hO) _ hnd _ hne

/-- The `nondetElim` level is valid for the lifted target when the next recorded phase is
    the path explorer: the level lifts at the unit of the procedure the explorer's carrier
    names (`RuntimeBackLink.linkedRenaming`), which `nondetElim` maps to that procedure's unit
    in the explorer's input, or, for the obligation of a lemma, at the lemma's declaration
    check (`symExecLemmaCheck?`). -/
private theorem level_nondetElim_symExec [LiftWorkBudget] (π : String → Option Procedure)
    (r next : PhaseRecord) (options : VerifyOptions) (moreFns : @Lambda.Factory CoreLParams)
    (hr : r.phase = nondetElimCexLink NondetElim.nondetElimPipelinePhase)
    (hP : NondetElim.nondetElimPipelinePhase.Produces r.input r.output)
    (hchain : r.output = next.input)
    (hn : next.phase = symExecCexLink options moreFns)
    (rest : List RuntimeBackLink) (target : Target) (procName0 : Option String)
    (last : List Statement) :
    LinkPreservesAtT π r.link (runtimeState target procName0 (next.link :: rest)).1
      (runtimeState target procName0 (next.link :: rest)).2
      ((runtimeUnits target procName0 (r.link :: next.link :: rest)).headD [])
      ((runtimeUnits target procName0 (next.link :: rest)).headD last) := by
  refine PhaseRecord.link_preservesAtT hr
    (nondetElimCexLink_upstream _ _ _)
    (fun w => @nondetElimCexLink_linkPreservesAtT w _ π _ _ _ _ _ _ fun hnd hne => ?_)
  simp only [hn, hr, PhaseRecord.link, CexLift.RuntimeLink.buildWhere, symExecCexLink,
    nondetElimCexLink, RuntimeBackLink.withPrograms, CexLift.runtimeUnits, CexLift.runtimeState,
    List.headD_cons]
    at hnd hne ⊢
  generalize CexLift.runtimeState target procName0 rest = st at hnd hne ⊢
  obtain ⟨t1, s1⟩ := st
  generalize symExecLemmaCheck? _ _ _ _ t1 = c at hnd hne ⊢
  rcases c with _ | id
  case some => exact absurd rfl (hnd id)
  have hd1 : ∀ id, t1 ≠ .declCheck id := by
    rintro id rfl
    exact hnd id rfl
  simp only [← hchain] at hnd hne ⊢
  rw [sourceUnitFor_fst _ _ _ hd1, sourceUnitFor_snd _ _ hd1]
  exact sourceUnitFor_stable
    (Block.nondetElim · 0 (NondetElim.chosenPrefix r.input))
    (fun m _ _ => nondetElimPhase_unitNamed_linkStart hP m)
    (fun m hI hO => by simp [nondetElimPhase_hasProc hP, hI] at hO) _ hnd _ hne

/-- Close a level of the statement-lowering phases whose wiring is valid at every pair for every
    target. -/
macro "level_any_head" : tactic => `(tactic| first
  | (refine levelOKT_of_any (pp := stringsToSmtCexLink ?_) ?_ ?_
       (@stringsToSmtCexLink_linkPreservesAt · _ _) _ _ _ _
     rotate_left
     assumption
     exact stringsToSmtCexLink_upstream _)
  | (refine levelOKT_of_any (pp := noLiftCexLink ?_) ?_ ?_
       (@noLiftCexLink_linkPreservesAt · _ _) _ _ _ _
     rotate_left
     assumption
     exact noLiftCexLink_upstream _)
  | (refine levelOKT_of_any (pp := withDirectCexLink ?_) ?_ ?_
       (@withDirectCexLink_linkPreservesAt · _ _) _ _ _ _
     rotate_left
     assumption
     exact withDirectCexLink_upstream _)
  | (refine levelOKT_of_any (pp := unchangedLabelCexLink ?_) ?_ ?_
       (@unchangedLabelCexLink_linkPreservesAt · _ _) _ _ _ _
     rotate_left
     assumption
     exact unchangedLabelCexLink_upstream _)
  | (refine levelOKT_of_any (pp := headOnlyCexLink ?_) ?_ ?_
       (@headOnlyCexLink_linkPreservesAt · _ _) _ _ _ _
     rotate_left
     assumption
     exact headOnlyCexLink_upstream _))

/-- Close a level of the remaining phases whose wiring is valid at every pair for every
    target. -/
macro "level_any_rest" : tactic => `(tactic| first
  | (refine levelOKT_of_any (pp := segmentTopCexLink ?_) ?_ ?_
       (@segmentTopCexLink_linkPreservesAt · _ _) _ _ _ _
     rotate_left
     assumption
     exact segmentTopCexLink_upstream _)
  | (refine levelOKT_of_any (pp := callElimCexLink ?_) ?_ ?_
       (@callElimCexLink_linkPreservesAt · _ _) _ _ _ _
     rotate_left
     assumption
     exact callElimCexLink_upstream _)
  | (refine levelOKT_of_any (pp := precondElimCexLink ?_) ?_ ?_
       (@precondElimCexLink_linkPreservesAt · _ _) _ _ _ _
     rotate_left
     assumption
     exact precondElimCexLink_upstream _)
  | (refine levelOKT_of_any (pp := insertLoopInvCexLink ?_) ?_ ?_
       (@insertLoopInvCexLink_linkPreservesAt · _ _) _ _ _ _
     rotate_left
     assumption
     exact insertLoopInvCexLink_upstream _)
  | (refine levelOKT_of_any (pp := loopElimCexLink ?_) ?_ ?_
       (@loopElimCexLink_linkPreservesAt · _ _) _ _ _ _
     rotate_left
     assumption
     exact loopElimCexLink_upstream _)
  | (refine levelOKT_of_any (pp := symbolicEvalCexLink ?_) ?_ ?_
       (@symbolicEvalCexLink_linkPreservesAt · _ _) _ _ _ _
     rotate_left
     assumption
     exact symbolicEvalCexLink_upstream _)
  | exact levelOKT_of_any (pp := declObligationsCexLink _) ‹_›
      (declObligationsCexLink_upstream _)
      (@declObligationsCexLink_linkPreservesAt · _ _) _ _ _ _
  | exact levelOKT_of_any (pp := wpCexLink _ _) ‹_›
      (wpCexLink_upstream _ _)
      (@wpCexLink_linkPreservesAt · _ _ _) _ _ _ _
  | exact levelOKT_of_any (pp := ssaCexLink _ _) ‹_›
      (ssaCexLink_upstream _ _)
      (@ssaCexLink_linkPreservesAt · _ _ _) _ _ _ _
  | (refine levelOKT_of_any (pp := initErasureCexLink ?_) ?_ ?_
       (@initErasureCexLink_linkPreservesAt · _ _) _ _ _ _
     rotate_left
     assumption
     exact initErasureCexLink_upstream _))

/-- Close a level whose wiring is valid at every pair for every target. -/
macro "level_any" : tactic => `(tactic| first | level_any_head | level_any_rest)

/-- **The verifier links the phases the soundness theorems are stated over.**  Split after type
    checking (`splitAfterTypeCheck`, as `verifyPipeline` splits its phases), the default order
    gives its leading phases up to type checking (`coreTypeCheckPhases`), which run without
    carriers, and the linked phases (`coreLinkedPhases`) of `coreLinkedPhases_levelsOKT` and
    `verify_counterexample_sound_pipeline`, for every `options`. -/
theorem splitAfterTypeCheck_corePipelinePhases (options : VerifyOptions)
    (moreFns : @Lambda.Factory CoreLParams) :
    splitAfterTypeCheck (corePipelinePhases options moreFns) =
      (coreTypeCheckPhases options moreFns, coreLinkedPhases options moreFns) := by
  have htc : (typeCheckPipelinePhase options none moreFns).phase.name =
      (typeCheckPipelinePhase).phase.name := rfl
  unfold corePipelinePhases coreTypeCheckPhases coreLinkedPhases coreStatementLinkedPhases
    transformTypeCheckPhases transformLinkedPhases
  rcases hv : options.vcgen <;>
    simp [splitAfterTypeCheck, hv, passiveVCGenPhases, noLiftCexLink, unchangedLabelCexLink,
      htc]

set_option maxHeartbeats 500000 in
-- One declaration closes every level of each of the eight phase lists of the production
-- pipeline (about 140 levels, each by `level_any`), which exceeds the default budget.
/-- **Every level of the production pipeline is valid for the lifted target.**  Along a
    successful run of `coreStatementLinkedPhases options moreFns` from `p`, every recorded link is
    valid at its unit pair for the target the runtime fold lifts it for (`LevelsOKT`), for
    any procedure table, target, starting procedure and final unit, provided, when a subset
    of the procedures is verified, the procedure names of `p` are unique
    (`Program.ProcNamesUnique`).

    The verifier runs these phases on the program its leading phases up to type checking return
    (`coreTypeCheckPhases`, `splitAfterTypeCheck`), so `p` is that program: a confirmed
    counterexample is a failing run of the program type checking returns. The source text has
    no semantics until its operators are annotated, and the verifier's pass verdicts are about
    that same program. `verify_counterexample_sound_pipeline_of_source` starts from the source program. -/
theorem coreStatementLinkedPhases_levelsOKT [LiftWorkBudget] (π : String → Option Procedure)
    (p : Program)
    (options : VerifyOptions) (moreFns : @Lambda.Factory CoreLParams) (pk : Program)
    (links : List RuntimeBackLink) (records : List PhaseRecord)
    (hrec : RunRecords p (coreStatementLinkedPhases options moreFns) pk links records)
    (hmap : records.map (·.phase) = coreStatementLinkedPhases options moreFns)
    (huniq : options.proceduresToVerify.isSome → p.ProcNamesUnique)
    (last : List Statement) (target : Target) (procName0 : Option String) :
    LevelsOKT π last target procName0 links := by
  obtain ⟨rfl, hch, hhead, -, hprod⟩ := hrec
  rcases hv : options.vcgen with _ | _ | _ | _ | _
  case uwp | usp =>
    simp only [coreStatementLinkedPhases, hv] at hmap
    refine levelsOKT_ofAny π last target procName0 _ (fun q hq => ?_) (fun q hq => ?_) records
      hmap
    all_goals rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨q0, -, rfl⟩ := List.mem_map.1 hq
      exact passiveVCGenLink_upstream moreFns q0
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact unchangedLabelCexLink_upstream _
      · rw [List.mem_singleton.1 hq]
        exact stringsToSmtCexLink_upstream _
    · obtain ⟨q0, -, rfl⟩ := List.mem_map.1 hq
      exact fun w => @passiveVCGenLink_linkPreservesAt w moreFns q0 π
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact fun w => @unchangedLabelCexLink_linkPreservesAt w _ π
      · rw [List.mem_singleton.1 hq]
        exact fun w => @stringsToSmtCexLink_linkPreservesAt w _ π
  all_goals
    rcases hp : options.proceduresToVerify with _ | ps <;>
      simp only [coreStatementLinkedPhases, transformLinkedPhases, procedureFilterPhases, hp, hv,
        preSymbolicEval_wired, wpVCGen_wired, Bool.false_eq_true, ite_true, ite_false,
        List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.append_nil,
        List.map_eq_cons_iff, List.map_eq_nil_iff] at hmap
  case symexec.none =>
    obtain ⟨rd, _, rfl, hdA, hmap⟩ := hmap
    obtain ⟨r1, _, rfl, h1, r2, _, rfl, h2, r3, _, rfl, h3, hmap⟩ := hmap
    obtain ⟨r4, _, rfl, h4, r5, _, rfl, h5, hmap⟩ := hmap
    obtain ⟨r6, _, rfl, h6, r7, _, rfl, h7, r8, _, rfl, h8, r9, _, rfl, h9, hmap⟩ := hmap
    obtain ⟨r10, _, rfl, h10, r11, _, rfl, h11, r12, _, rfl, h12, r13, _, rfl, h13, hmap⟩ := hmap
    obtain ⟨r14, _, rfl, h14, r15, _, rfl, h15, r16, _, rfl, h16, r17, _, rfl, h17, r18, _, rfl, h18, rfl⟩ := hmap
    obtain ⟨hcd, hch⟩ := hch
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10,
      hc11, hc12, hc13, hc14, hc15, hc16, hc17, -⟩ := hch
    have hP4 := h4 ▸ (hprod r4 (by simp)).2
    have hP12 := h12 ▸ (hprod r12 (by simp)).2
    simp only [List.map_cons, List.map_nil]
    refine ⟨?ed, ?_⟩
    case ed => level_any
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    case refine_4 =>
      exact level_termCheck π r4 r5 h4 hP4 hc4
        (.of h5 fun _ _ => ⟨_, _, _, rfl, fun _ _ => rfl⟩)
        (PhaseRecord.sourceUnit_nil_of h5 fun _ _ => ⟨_, _, rfl⟩) _ _ _ _
    case refine_12 =>
      exact level_nondetElim_symExec π r12 r13 _ _ h12 hP12 hc12 h13 _ _ _ _
    case refine_13 =>
      exact levelOKT_of_any h13 (symExecCexLink_upstream _ _ _)
        (@symExecCexLink_linkPreservesAt · _ _ _ _) _ _ _ _
    all_goals level_any
  case symexec.some =>
    obtain ⟨rd, _, rfl, hdA, hmap⟩ := hmap
    obtain ⟨r1, _, rfl, h1, r2, _, rfl, h2, r3, _, rfl, h3, r4, _, rfl, h4, hmap⟩ := hmap
    obtain ⟨r5, _, rfl, h5, r6, _, rfl, h6, r7, _, rfl, h7, r8, _, rfl, h8, hmap⟩ := hmap
    obtain ⟨r9, _, rfl, h9, r10, _, rfl, h10, r11, _, rfl, h11, r12, _, rfl, h12, hmap⟩ := hmap
    obtain ⟨r13, _, rfl, h13, r14, _, rfl, h14, r15, _, rfl, h15, r16, _, rfl, h16, hmap⟩ := hmap
    obtain ⟨r17, _, rfl, h17, r18, _, rfl, h18, r19, _, rfl, h19, r20, _, rfl, h20, rfl⟩ := hmap
    obtain ⟨hcd, hch⟩ := hch
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10,
      hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, -⟩ := hch
    have hud : rd.input.ProcNamesUnique := hhead rd rfl ▸ huniq (by simp [hp])
    have hu1 : r1.input.ProcNamesUnique :=
      hcd ▸ desugarAssertsPhase_procNamesUnique (hdA ▸ (hprod rd (by simp)).2 :) hud
    have hu2 : r2.input.ProcNamesUnique := hc1 ▸ eraseAscriptionsPhase_procNamesUnique
      (h1 ▸ (hprod r1 (by simp)).2 :) hu1
    have hP2 := h2 ▸ (hprod r2 (by simp)).2
    have hP5 := h5 ▸ (hprod r5 (by simp)).2
    have hP8 := h8 ▸ (hprod r8 (by simp)).2
    have hP14 := h14 ▸ (hprod r14 (by simp)).2
    have hu3 : r3.input.ProcNamesUnique :=
      hc2 ▸ filterProceduresPhase_procNamesUnique hP2 hu2
    have hu4 : r4.input.ProcNamesUnique :=
      hc3 ▸ cfgLoopElimPhase_procNamesUnique (h3 ▸ (hprod r3 (by simp)).2 :) hu3
    have hu5 : r5.input.ProcNamesUnique :=
      hc4 ▸ callElimPhase_procNamesUnique (h4 ▸ (hprod r4 (by simp)).2 :) hu4
    have hu6 : r6.input.ProcNamesUnique := hc5 ▸ termCheckPhase_procNamesUnique hP5 hu5
    have hu7 : r7.input.ProcNamesUnique :=
      hc6 ▸ precondElimPhase_procNamesUnique (h6 ▸ (hprod r6 (by simp)).2 :) hu6
    have hu8 : r8.input.ProcNamesUnique :=
      hc7 ▸ seqTotalizePhase_procNamesUnique (h7 ▸ (hprod r7 (by simp)).2 :) hu7
    simp only [List.map_cons, List.map_nil]
    refine ⟨?ed, ?_⟩
    case ed => level_any
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    case refine_2 =>
      exact level_filter π r2 r3 _ true h2
        (filterProceduresPhase_filter_unique hP2 hu2) hc2
        (.of h3 fun _ _ => ⟨_, _, _, rfl, fun _ _ => rfl⟩)
        (PhaseRecord.sourceUnit_nil_of h3 fun _ _ => ⟨_, _, rfl⟩) _ _ _ _
    case refine_5 =>
      exact level_termCheck π r5 r6 h5 hP5 hc5
        (.of h6 fun _ _ => ⟨_, _, _, rfl, fun _ _ => rfl⟩)
        (PhaseRecord.sourceUnit_nil_of h6 fun _ _ => ⟨_, _, rfl⟩) _ _ _ _
    case refine_8 =>
      exact level_filter π r8 r9 _ false h8
        (filterProceduresPhase_filter_unique hP8 hu8) hc8
        (.of h9 fun _ _ => ⟨_, _, _, rfl, fun _ _ => rfl⟩)
        (PhaseRecord.sourceUnit_nil_of h9 fun _ _ => ⟨_, _, rfl⟩) _ _ _ _
    case refine_14 =>
      exact level_nondetElim_symExec π r14 r15 _ _ h14 hP14 hc14 h15 _ _ _ _
    case refine_15 =>
      exact levelOKT_of_any h15 (symExecCexLink_upstream _ _ _)
        (@symExecCexLink_linkPreservesAt · _ _ _ _) _ _ _ _
    all_goals level_any
  case symbolic.none =>
    obtain ⟨rd, _, rfl, hdA, hmap⟩ := hmap
    obtain ⟨r0, _, rfl, h0, hmap⟩ := hmap
    obtain ⟨r1, _, rfl, h1, r2, _, rfl, h2, r3, _, rfl, h3, hmap⟩ := hmap
    obtain ⟨r4, _, rfl, h4, r5, _, rfl, h5, hmap⟩ := hmap
    obtain ⟨r6, _, rfl, h6, r7, _, rfl, h7, r8, _, rfl, h8, r9, _, rfl, h9, hmap⟩ := hmap
    obtain ⟨r10, _, rfl, h10, r11, _, rfl, h11, r12, _, rfl, h12, r13, _, rfl, h13, hmap⟩ := hmap
    obtain ⟨r14, _, rfl, h14, r15, _, rfl, h15, r16, _, rfl, h16, r17, _, rfl, h17, rfl⟩ := hmap
    obtain ⟨hcd, hch⟩ := hch
    obtain ⟨hc0, hch⟩ := hch
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15,
      hc16, -⟩ := hch
    have hP3 := h3 ▸ (hprod r3 (by simp)).2
    have hP11 := h11 ▸ (hprod r11 (by simp)).2
    simp only [List.map_cons, List.map_nil]
    refine ⟨?ed, ?_⟩
    case ed => level_any
    refine ⟨?e0, ?_⟩
    case e0 => level_any
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    case refine_3 =>
      exact level_termCheck π r3 r4 h3 hP3 hc3
        (.of h4 fun _ _ => ⟨_, _, _, rfl, fun _ _ => rfl⟩)
        (PhaseRecord.sourceUnit_nil_of h4 fun _ _ => ⟨_, _, rfl⟩) _ _ _ _
    case refine_11 => exact level_nondetElim_symbolicEval π r11 r12 _ _ h11 hP11 hc11 h12 _ _ _ _
    all_goals level_any
  case wp.none =>
    obtain ⟨rd, _, rfl, hdA, hmap⟩ := hmap
    obtain ⟨r0, _, rfl, h0, hmap⟩ := hmap
    obtain ⟨r1, _, rfl, h1, r2, _, rfl, h2, r3, _, rfl, h3, hmap⟩ := hmap
    obtain ⟨r4, _, rfl, h4, r5, _, rfl, h5, hmap⟩ := hmap
    obtain ⟨r6, _, rfl, h6, r7, _, rfl, h7, r8, _, rfl, h8, r9, _, rfl, h9, hmap⟩ := hmap
    obtain ⟨r10, _, rfl, h10, r11, _, rfl, h11, r12, _, rfl, h12, r13, _, rfl, h13, hmap⟩ := hmap
    obtain ⟨r14, _, rfl, h14, r15, _, rfl, h15, r16, _, rfl, h16, r17, _, rfl, h17, hmap⟩ := hmap
    obtain ⟨r18, _, rfl, h18, r19, _, rfl, h19, r20, _, rfl, h20, rfl⟩ := hmap
    obtain ⟨hcd, hch⟩ := hch
    obtain ⟨hc0, hch⟩ := hch
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16,
      hc17, hc18, -⟩ := hch
    have hP3 := h3 ▸ (hprod r3 (by simp)).2
    have hP11 := h11 ▸ (hprod r11 (by simp)).2
    simp only [List.map_cons, List.map_nil]
    refine ⟨?ed, ?_⟩
    case ed => level_any
    refine ⟨?e0, ?_⟩
    case e0 => level_any
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    case refine_3 =>
      exact level_termCheck π r3 r4 h3 hP3 hc3
        (.of h4 fun _ _ => ⟨_, _, _, rfl, fun _ _ => rfl⟩)
        (PhaseRecord.sourceUnit_nil_of h4 fun _ _ => ⟨_, _, rfl⟩) _ _ _ _
    case refine_11 =>
      exact level_nondetElim π r11 r12 h11 hP11 hc11
        (.of h12 fun _ _ => ⟨_, _, _, rfl, fun _ _ => rfl⟩)
        (PhaseRecord.sourceUnit_nil_of h12 fun _ _ => ⟨_, _, rfl⟩) _ _ _ _
    all_goals level_any
  case symbolic.some =>
    obtain ⟨rd, _, rfl, hdA, hmap⟩ := hmap
    obtain ⟨r0, _, rfl, h0, hmap⟩ := hmap
    obtain ⟨r1, _, rfl, h1, r2, _, rfl, h2, r3, _, rfl, h3, r4, _, rfl, h4, hmap⟩ := hmap
    obtain ⟨r5, _, rfl, h5, r6, _, rfl, h6, r7, _, rfl, h7, hmap⟩ := hmap
    obtain ⟨r8, _, rfl, h8, r9, _, rfl, h9, hmap⟩ := hmap
    obtain ⟨r10, _, rfl, h10, r11, _, rfl, h11, r12, _, rfl, h12, r13, _, rfl, h13, hmap⟩ := hmap
    obtain ⟨r14, _, rfl, h14, r15, _, rfl, h15, r16, _, rfl, h16, r17, _, rfl, h17, r18, _,
      rfl, h18, r19, _, rfl, h19, rfl⟩ := hmap
    obtain ⟨hcd, hch⟩ := hch
    obtain ⟨hc0, hch⟩ := hch
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16,
      hc17, hc18, -⟩ := hch
    have hud : rd.input.ProcNamesUnique := hhead rd rfl ▸ huniq (by simp [hp])
    have hu0 : r0.input.ProcNamesUnique :=
      hcd ▸ desugarAssertsPhase_procNamesUnique (hdA ▸ (hprod rd (by simp)).2 :) hud
    have hu1 : r1.input.ProcNamesUnique :=
      hc0 ▸ eraseAscriptionsPhase_procNamesUnique (h0 ▸ (hprod r0 (by simp)).2 :) hu0
    have hP1 := h1 ▸ (hprod r1 (by simp)).2
    have hP4 := h4 ▸ (hprod r4 (by simp)).2
    have hP7 := h7 ▸ (hprod r7 (by simp)).2
    have hP13 := h13 ▸ (hprod r13 (by simp)).2
    have hu2 : r2.input.ProcNamesUnique :=
      hc1 ▸ filterProceduresPhase_procNamesUnique hP1 hu1
    have hu3 : r3.input.ProcNamesUnique := by
      rw [← hc2, assertFactPhase_output (h2 ▸ (hprod r2 (by simp)).2 :)]
      exact hu2
    have hu4 : r4.input.ProcNamesUnique :=
      hc3 ▸ callElimPhase_procNamesUnique (h3 ▸ (hprod r3 (by simp)).2 :) hu3
    have hu5 : r5.input.ProcNamesUnique :=
      hc4 ▸ termCheckPhase_procNamesUnique hP4 hu4
    have hu6 : r6.input.ProcNamesUnique :=
      hc5 ▸ precondElimPhase_procNamesUnique (h5 ▸ (hprod r5 (by simp)).2 :) hu5
    have hu7 : r7.input.ProcNamesUnique :=
      hc6 ▸ seqTotalizePhase_procNamesUnique (h6 ▸ (hprod r6 (by simp)).2 :) hu6
    simp only [List.map_cons, List.map_nil]
    refine ⟨?ed, ?_⟩
    case ed => level_any
    refine ⟨?e0, ?_⟩
    case e0 => level_any
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    case refine_1 =>
      exact level_filter π r1 r2 _ true h1
        (filterProceduresPhase_filter_unique hP1 hu1) hc1
        (.of h2 fun _ _ =>
          ⟨_, _, _, rfl, fun _ _ => rfl⟩)
        (PhaseRecord.sourceUnit_nil_of h2 fun _ _ => ⟨_, _, rfl⟩) _ _ _ _
    case refine_4 =>
      exact level_termCheck π r4 r5 h4 hP4 hc4
        (.of h5 fun _ _ => ⟨_, _, _, rfl, fun _ _ => rfl⟩)
        (PhaseRecord.sourceUnit_nil_of h5 fun _ _ => ⟨_, _, rfl⟩) _ _ _ _
    case refine_7 =>
      exact level_filter π r7 r8 _ false h7
        (filterProceduresPhase_filter_unique hP7 hu7) hc7
        (.of h8 fun _ _ => ⟨_, _, _, rfl, fun _ _ => rfl⟩)
        (PhaseRecord.sourceUnit_nil_of h8 fun _ _ => ⟨_, _, rfl⟩) _ _ _ _
    case refine_13 => exact level_nondetElim_symbolicEval π r13 r14 _ _ h13 hP13 hc13 h14 _ _ _ _
    all_goals level_any
  case wp.some =>
    obtain ⟨rd, _, rfl, hdA, hmap⟩ := hmap
    obtain ⟨r0, _, rfl, h0, hmap⟩ := hmap
    obtain ⟨r1, _, rfl, h1, r2, _, rfl, h2, r3, _, rfl, h3, r4, _, rfl, h4, hmap⟩ := hmap
    obtain ⟨r5, _, rfl, h5, r6, _, rfl, h6, r7, _, rfl, h7, hmap⟩ := hmap
    obtain ⟨r8, _, rfl, h8, r9, _, rfl, h9, hmap⟩ := hmap
    obtain ⟨r10, _, rfl, h10, r11, _, rfl, h11, r12, _, rfl, h12, r13, _, rfl, h13, hmap⟩ := hmap
    obtain ⟨r14, _, rfl, h14, r15, _, rfl, h15, r16, _, rfl, h16, r17, _, rfl, h17, hmap⟩ := hmap
    obtain ⟨r18, _, rfl, h18, r19, _, rfl, h19, r20, _, rfl, h20, r21, _, rfl, h21, r22, _, rfl, h22, rfl⟩ := hmap
    obtain ⟨hcd, hch⟩ := hch
    obtain ⟨hc0, hch⟩ := hch
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16,
      hc17, hc18, hc19, hc20, -⟩ := hch
    have hud : rd.input.ProcNamesUnique := hhead rd rfl ▸ huniq (by simp [hp])
    have hu0 : r0.input.ProcNamesUnique :=
      hcd ▸ desugarAssertsPhase_procNamesUnique (hdA ▸ (hprod rd (by simp)).2 :) hud
    have hu1 : r1.input.ProcNamesUnique :=
      hc0 ▸ eraseAscriptionsPhase_procNamesUnique (h0 ▸ (hprod r0 (by simp)).2 :) hu0
    have hP1 := h1 ▸ (hprod r1 (by simp)).2
    have hP4 := h4 ▸ (hprod r4 (by simp)).2
    have hP7 := h7 ▸ (hprod r7 (by simp)).2
    have hP13 := h13 ▸ (hprod r13 (by simp)).2
    have hu2 : r2.input.ProcNamesUnique :=
      hc1 ▸ filterProceduresPhase_procNamesUnique hP1 hu1
    have hu3 : r3.input.ProcNamesUnique := by
      rw [← hc2, assertFactPhase_output (h2 ▸ (hprod r2 (by simp)).2 :)]
      exact hu2
    have hu4 : r4.input.ProcNamesUnique :=
      hc3 ▸ callElimPhase_procNamesUnique (h3 ▸ (hprod r3 (by simp)).2 :) hu3
    have hu5 : r5.input.ProcNamesUnique :=
      hc4 ▸ termCheckPhase_procNamesUnique hP4 hu4
    have hu6 : r6.input.ProcNamesUnique :=
      hc5 ▸ precondElimPhase_procNamesUnique (h5 ▸ (hprod r5 (by simp)).2 :) hu5
    have hu7 : r7.input.ProcNamesUnique :=
      hc6 ▸ seqTotalizePhase_procNamesUnique (h6 ▸ (hprod r6 (by simp)).2 :) hu6
    simp only [List.map_cons, List.map_nil]
    refine ⟨?ed, ?_⟩
    case ed => level_any
    refine ⟨?e0, ?_⟩
    case e0 => level_any
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    case refine_1 =>
      exact level_filter π r1 r2 _ true h1
        (filterProceduresPhase_filter_unique hP1 hu1) hc1
        (.of h2 fun _ _ =>
          ⟨_, _, _, rfl, fun _ _ => rfl⟩)
        (PhaseRecord.sourceUnit_nil_of h2 fun _ _ => ⟨_, _, rfl⟩) _ _ _ _
    case refine_4 =>
      exact level_termCheck π r4 r5 h4 hP4 hc4
        (.of h5 fun _ _ => ⟨_, _, _, rfl, fun _ _ => rfl⟩)
        (PhaseRecord.sourceUnit_nil_of h5 fun _ _ => ⟨_, _, rfl⟩) _ _ _ _
    case refine_7 =>
      exact level_filter π r7 r8 _ false h7
        (filterProceduresPhase_filter_unique hP7 hu7) hc7
        (.of h8 fun _ _ => ⟨_, _, _, rfl, fun _ _ => rfl⟩)
        (PhaseRecord.sourceUnit_nil_of h8 fun _ _ => ⟨_, _, rfl⟩) _ _ _ _
    case refine_13 =>
      exact level_nondetElim π r13 r14 h13 hP13 hc13
        (.of h14 fun _ _ => ⟨_, _, _, rfl, fun _ _ => rfl⟩)
        (PhaseRecord.sourceUnit_nil_of h14 fun _ _ => ⟨_, _, rfl⟩) _ _ _ _
    all_goals level_any
  case leanComp.none | leanStep.none =>
    obtain ⟨rd, _, rfl, hdA, hmap⟩ := hmap
    obtain ⟨r0, _, rfl, h0, hmap⟩ := hmap
    obtain ⟨r1, _, rfl, h1, r2, _, rfl, h2, r3, _, rfl, h3, hmap⟩ := hmap
    obtain ⟨r4, _, rfl, h4, r5, _, rfl, h5, hmap⟩ := hmap
    obtain ⟨r6, _, rfl, h6, r7, _, rfl, h7, r8, _, rfl, h8, r9, _, rfl, h9, hmap⟩ := hmap
    obtain ⟨r10, _, rfl, h10, r11, _, rfl, h11, r12, _, rfl, h12, r13, _, rfl, h13, rfl⟩ := hmap
    obtain ⟨hcd, hch⟩ := hch
    obtain ⟨hc0, hch⟩ := hch
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, -⟩ := hch
    have hP3 := h3 ▸ (hprod r3 (by simp)).2
    have hP11 := h11 ▸ (hprod r11 (by simp)).2
    simp only [List.map_cons, List.map_nil]
    refine ⟨?ed, ?_⟩
    case ed => level_any
    refine ⟨?e0, ?_⟩
    case e0 => level_any
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    case refine_3 =>
      exact level_termCheck π r3 r4 h3 hP3 hc3
        (.of h4 fun _ _ => ⟨_, _, _, rfl, fun _ _ => rfl⟩)
        (PhaseRecord.sourceUnit_nil_of h4 fun _ _ => ⟨_, _, rfl⟩) _ _ _ _
    case refine_11 =>
      exact level_nondetElim π r11 r12 h11 hP11 hc11
        (.of h12 fun _ _ => ⟨_, _, _, rfl, fun _ _ => rfl⟩)
        (PhaseRecord.sourceUnit_nil_of h12 fun _ _ => ⟨_, _, rfl⟩) _ _ _ _
    all_goals level_any
  case leanComp.some | leanStep.some =>
    obtain ⟨rd, _, rfl, hdA, hmap⟩ := hmap
    obtain ⟨r0, _, rfl, h0, hmap⟩ := hmap
    obtain ⟨r1, _, rfl, h1, r2, _, rfl, h2, r3, _, rfl, h3, r4, _, rfl, h4, hmap⟩ := hmap
    obtain ⟨r5, _, rfl, h5, r6, _, rfl, h6, r7, _, rfl, h7, hmap⟩ := hmap
    obtain ⟨r8, _, rfl, h8, r9, _, rfl, h9, hmap⟩ := hmap
    obtain ⟨r10, _, rfl, h10, r11, _, rfl, h11, r12, _, rfl, h12, r13, _, rfl, h13, hmap⟩ := hmap
    obtain ⟨r14, _, rfl, h14, r15, _, rfl, h15, rfl⟩ := hmap
    obtain ⟨hcd, hch⟩ := hch
    obtain ⟨hc0, hch⟩ := hch
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, -⟩ := hch
    have hud : rd.input.ProcNamesUnique := hhead rd rfl ▸ huniq (by simp [hp])
    have hu0 : r0.input.ProcNamesUnique :=
      hcd ▸ desugarAssertsPhase_procNamesUnique (hdA ▸ (hprod rd (by simp)).2 :) hud
    have hu1 : r1.input.ProcNamesUnique :=
      hc0 ▸ eraseAscriptionsPhase_procNamesUnique (h0 ▸ (hprod r0 (by simp)).2 :) hu0
    have hP1 := h1 ▸ (hprod r1 (by simp)).2
    have hP4 := h4 ▸ (hprod r4 (by simp)).2
    have hP7 := h7 ▸ (hprod r7 (by simp)).2
    have hP13 := h13 ▸ (hprod r13 (by simp)).2
    have hu2 : r2.input.ProcNamesUnique :=
      hc1 ▸ filterProceduresPhase_procNamesUnique hP1 hu1
    have hu3 : r3.input.ProcNamesUnique := by
      rw [← hc2, assertFactPhase_output (h2 ▸ (hprod r2 (by simp)).2 :)]
      exact hu2
    have hu4 : r4.input.ProcNamesUnique :=
      hc3 ▸ callElimPhase_procNamesUnique (h3 ▸ (hprod r3 (by simp)).2 :) hu3
    have hu5 : r5.input.ProcNamesUnique :=
      hc4 ▸ termCheckPhase_procNamesUnique hP4 hu4
    have hu6 : r6.input.ProcNamesUnique :=
      hc5 ▸ precondElimPhase_procNamesUnique (h5 ▸ (hprod r5 (by simp)).2 :) hu5
    have hu7 : r7.input.ProcNamesUnique :=
      hc6 ▸ seqTotalizePhase_procNamesUnique (h6 ▸ (hprod r6 (by simp)).2 :) hu6
    simp only [List.map_cons, List.map_nil]
    refine ⟨?ed, ?_⟩
    case ed => level_any
    refine ⟨?e0, ?_⟩
    case e0 => level_any
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    case refine_1 =>
      exact level_filter π r1 r2 _ true h1
        (filterProceduresPhase_filter_unique hP1 hu1) hc1
        (.of h2 fun _ _ =>
          ⟨_, _, _, rfl, fun _ _ => rfl⟩)
        (PhaseRecord.sourceUnit_nil_of h2 fun _ _ => ⟨_, _, rfl⟩) _ _ _ _
    case refine_4 =>
      exact level_termCheck π r4 r5 h4 hP4 hc4
        (.of h5 fun _ _ => ⟨_, _, _, rfl, fun _ _ => rfl⟩)
        (PhaseRecord.sourceUnit_nil_of h5 fun _ _ => ⟨_, _, rfl⟩) _ _ _ _
    case refine_7 =>
      exact level_filter π r7 r8 _ false h7
        (filterProceduresPhase_filter_unique hP7 hu7) hc7
        (.of h8 fun _ _ => ⟨_, _, _, rfl, fun _ _ => rfl⟩)
        (PhaseRecord.sourceUnit_nil_of h8 fun _ _ => ⟨_, _, rfl⟩) _ _ _ _
    case refine_13 =>
      exact level_nondetElim π r13 r14 h13 hP13 hc13
        (.of h14 fun _ _ => ⟨_, _, _, rfl, fun _ _ => rfl⟩)
        (PhaseRecord.sourceUnit_nil_of h14 fun _ _ => ⟨_, _, rfl⟩) _ _ _ _
    all_goals level_any

/-- **Every level of the production pipeline is valid for the lifted target**, as
    `coreStatementLinkedPhases_levelsOKT` states it, along a successful run of
    `coreLinkedPhases options moreFns`: its phases have the statement back-links and transforms of
    `coreStatementLinkedPhases options moreFns` (under `--vcgen symexec`, `withSymExecCFGLink`
    changes their CFG back-links only). -/
theorem coreLinkedPhases_levelsOKT (π : String → Option Procedure) (p : Program)
    (options : VerifyOptions) (moreFns : @Lambda.Factory CoreLParams) (pk : Program)
    (links : LiftWorkBudget → List RuntimeBackLink) (w : LiftWorkBudget)
    (records : List PhaseRecord)
    (hrec : RunRecords p (coreLinkedPhases options moreFns) pk (links w) records)
    (hmap : records.map (·.phase) = coreLinkedPhases options moreFns)
    (huniq : options.proceduresToVerify.isSome → p.ProcNamesUnique)
    (last : List Statement) (target : Target) (procName0 : Option String) :
    LevelsOKT π last target procName0 (links w) := by
  have key : ∃ records', RunRecords p (coreStatementLinkedPhases options moreFns) pk (links w)
      records' ∧ records'.map (·.phase) = coreStatementLinkedPhases options moreFns := by
    rcases hv : options.vcgen with _ | _ | _ | _ | _ <;>
      simp only [coreLinkedPhases, hv] at hrec hmap
    all_goals first
      | exact ⟨records, hrec, hmap⟩
      | exact RunRecords.of_map (f := withSymExecCFGLink) (fun _ _ => rfl) (fun _ => rfl)
          (fun _ _ _ h => h) hrec hmap
  obtain ⟨records', hrec', hmap'⟩ := key
  exact coreStatementLinkedPhases_levelsOKT π p options moreFns pk (links w) records' hrec' hmap'
    huniq last target procName0

/-- A phase transform keeps unique procedure and lemma names unique: every program a run of it
    produces (`PipelinePhase.Produces`) from one with unique procedure and lemma names has unique
    procedure and lemma names. -/
private def KeepsProcLemmaNames (t : Program → Transform.CoreTransformM (Bool × Program)) :
    Prop :=
  ∀ a b, (∃ s s', Transform.runWith a (fun prog => do
    let (_, next) ← t prog
    return next) s = (.ok b, s')) → a.ProcLemmaNamesUnique → b.ProcLemmaNamesUnique

/-- Every phase of `coreLinkedPhases options moreFns` keeps unique procedure and lemma names
    unique (`KeepsProcLemmaNames`). -/
private theorem coreLinkedPhases_keepsProcLemmaNames (options : VerifyOptions)
    (moreFns : @Lambda.Factory CoreLParams) :
    ∀ q ∈ coreLinkedPhases options moreFns, KeepsProcLemmaNames q.transform := by
  have h0 : KeepsProcLemmaNames desugarAssertsPipelinePhase.transform :=
    fun _ _ => desugarAssertsPhase_procLemmaNamesUnique
  have h1 : KeepsProcLemmaNames eraseAscriptionsPipelinePhase.transform :=
    fun _ _ => eraseAscriptionsPhase_procLemmaNamesUnique
  have h2 : ∀ ps k, KeepsProcLemmaNames (filterProceduresPipelinePhase ps k).transform :=
    fun _ _ _ _ => filterProceduresPhase_procLemmaNamesUnique
  have h3 : ∀ f hc, KeepsProcLemmaNames (ProgramFact.assertPhase f hc).transform :=
    fun _ _ _ _ => assertPhase_procLemmaNamesUnique
  have h4 : KeepsProcLemmaNames cfgLoopElimPipelinePhase.transform :=
    fun _ _ => cfgLoopElimPhase_procLemmaNamesUnique
  have h5 : KeepsProcLemmaNames callElimPipelinePhase.transform :=
    fun _ _ => callElimPhase_procLemmaNamesUnique
  have h6 : KeepsProcLemmaNames seqTotalizePipelinePhase.transform :=
    fun _ _ => seqTotalizePhase_procLemmaNamesUnique
  have h7 : KeepsProcLemmaNames termCheckPipelinePhase.transform :=
    fun _ _ => termCheckPhase_procLemmaNamesUnique
  have h8 : ∀ m, KeepsProcLemmaNames (precondElimPipelinePhase m).transform :=
    fun _ _ _ => precondElimPhase_procLemmaNamesUnique
  have h9 : KeepsProcLemmaNames insertLoopInvariantAssertsPipelinePhase.transform :=
    fun _ _ => insertLoopInvariantAssertsPhase_procLemmaNamesUnique
  have h10 : KeepsProcLemmaNames loopElimPipelinePhase.transform :=
    fun _ _ => loopElimPhase_procLemmaNamesUnique
  have h11 : KeepsProcLemmaNames NondetElim.nondetElimPipelinePhase.transform :=
    fun _ _ => nondetElimPhase_procLemmaNamesUnique
  have h12 : KeepsProcLemmaNames genOpaqueTypeParamsPipelinePhase.transform :=
    fun _ _ => genOpaqueTypeParamsPhase_procLemmaNamesUnique
  have h13 : KeepsProcLemmaNames monomorphizeFunctionsPipelinePhase.transform :=
    fun _ _ => monomorphizeFunctionsPhase_procLemmaNamesUnique
  have h14 : KeepsProcLemmaNames simplifyPhase.transform :=
    fun _ _ => simplifyPhase_procLemmaNamesUnique
  have h15 : KeepsProcLemmaNames (declObligationsPipelinePhase options moreFns).transform :=
    fun _ _ => declObligationsPhase_procLemmaNamesUnique
  have h16 : KeepsProcLemmaNames (wpPipelinePhase moreFns).transform :=
    fun _ _ => wpPhase_procLemmaNamesUnique
  have h17 : KeepsProcLemmaNames (ssaPipelinePhase moreFns).transform :=
    fun _ _ => ssaPhase_procLemmaNamesUnique
  have h18 : KeepsProcLemmaNames (wpRewriteLoopPipelinePhase moreFns).transform :=
    fun _ _ => wpRewriteLoopPhase_procLemmaNamesUnique
  have h19 : ∀ m ps, KeepsProcLemmaNames (passiveVCPipelinePhase m ps).transform :=
    fun _ _ _ _ => passiveVCPhase_procLemmaNamesUnique
  have h20 : KeepsProcLemmaNames betaReducePipelinePhase.transform :=
    fun _ _ => betaReducePhase_procLemmaNamesUnique
  have h21 : KeepsProcLemmaNames contextualRewritePhase.transform :=
    fun _ _ => contextualRewritePhase_procLemmaNamesUnique
  have h22 : KeepsProcLemmaNames commonSubexprElimPhase.transform :=
    fun _ _ => commonSubexprElimPhase_procLemmaNamesUnique
  have h23 : KeepsProcLemmaNames separateVarNamesPipelinePhase.transform :=
    fun _ _ => separateVarNamesPhase_procLemmaNamesUnique
  have h24 : KeepsProcLemmaNames (lambdaLiftPipelinePhase moreFns).transform :=
    fun _ _ => lambdaLiftPhase_procLemmaNamesUnique
  have h25 : KeepsProcLemmaNames (symbolicEvalPipelinePhase options moreFns).transform :=
    fun _ _ h _ => symbolicEvalPhase_procLemmaNamesUnique h
  have h26 : KeepsProcLemmaNames (symExecPipelinePhase options moreFns).transform :=
    fun _ _ => symExecPhase_procLemmaNamesUnique
  have h27 : KeepsProcLemmaNames stringsToSmtPipelinePhase.transform :=
    fun _ _ => stringsToSmtPhase_procLemmaNamesUnique
  unfold coreLinkedPhases coreStatementLinkedPhases transformLinkedPhases
    preSymbolicEvalPipelinePhases wpVCGenPhases wpVCGenLink passiveVCGenPhases passiveVCGenMiddle
    passiveVCGenLink
    procedureFilterPhases
  rcases options.vcgen <;> rcases options.proceduresToVerify <;>
    simp only [List.forall_mem_cons,
      apply_ite PipelinePhase.transform, ite_self, unchangedLabelCexLink, passiveVCCexLink, passiveModelCexLink,
      callElimCexLink, termCheckCexLink, precondElimCexLink, insertLoopInvCexLink,
      loopElimCexLink, nondetElimCexLink, segmentTopCexLink, segmentInnerCexLink,
      withDirectCexLink, headOnlyCexLink, symbolicEvalCexLink, declObligationsCexLink,
      wpCexLink, ssaCexLink, initErasureCexLink, filterProceduresCexLink, withSymExecCFGLink,
      symExecCexLink, exactCexLinkT, insCexLinkIn, stringsToSmtCexLink, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.append_nil, List.drop_succ_cons, List.drop_zero,
      ↓reduceIte, Bool.false_eq_true, List.not_mem_nil, false_implies, implies_true, and_true,
      h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, h25, h26, h27]

/-- A run whose every phase keeps a property `P` of programs ends at a program with `P` when it
    starts at one. -/
private theorem runRecords_preserves [LiftWorkBudget] {P : Program → Prop} {s p : Program}
    {phases : List PipelinePhase} {links : List RuntimeBackLink} {records : List PhaseRecord}
    (hpres : ∀ q ∈ phases, ∀ a b, q.Produces a b → P a → P b)
    (h : RunRecords s phases p links records) (hs : P s) : P p := by
  obtain ⟨-, hch, hhead, hlast, hall⟩ := h
  induction records generalizing s with
  | nil => exact hlast ▸ hs
  | cons r rs ih =>
    have hr := hall r (by simp)
    have hout := hpres _ hr.1 _ _ hr.2 (hhead r rfl ▸ hs)
    cases rs with
    | nil => simpa using hlast ▸ hout
    | cons r' rs =>
      exact ih (hch.1 ▸ hout) hch.2 (fun x hx => by simp_all)
        (by simpa [List.getLast?_eq_some_getLast (List.cons_ne_nil r' rs)] using hlast)
        (fun q hq => hall q (List.mem_cons_of_mem _ hq))

/-- A run of the phases after type checking (`coreLinkedPhases options moreFns`) from a program
    with unique procedure and lemma names ends at a program with unique procedure and lemma
    names: every phase keeps them unique, under every VC generator. -/
theorem coreLinkedPhases_procLemmaNamesUnique [LiftWorkBudget] {options : VerifyOptions}
    {moreFns : @Lambda.Factory CoreLParams} {p pk : Program} {links : List RuntimeBackLink}
    {records : List PhaseRecord}
    (h : RunRecords p (coreLinkedPhases options moreFns) pk links records)
    (hu : p.ProcLemmaNamesUnique) : pk.ProcLemmaNamesUnique :=
  runRecords_preserves (coreLinkedPhases_keepsProcLemmaNames options moreFns) h hu

/-- A run of all the phases up to type checking (`coreTypeCheckPhases options moreFns`), in
    order, ends at a program with unique procedure and lemma names: the last of them is type
    checking, which establishes them. -/
theorem coreTypeCheckPhases_procLemmaNamesUnique [LiftWorkBudget] {options : VerifyOptions}
    {moreFns : @Lambda.Factory CoreLParams} {s p : Program} {links : List RuntimeBackLink}
    {records : List PhaseRecord}
    (h : RunRecords s (coreTypeCheckPhases options moreFns) p links records)
    (hmap : records.map (·.phase) = coreTypeCheckPhases options moreFns) :
    p.ProcLemmaNamesUnique := by
  have ht : (coreTypeCheckPhases options moreFns).getLast?.map (·.transform) =
      some (typeCheckPipelinePhase options (moreFns := moreFns)).transform := by
    unfold coreTypeCheckPhases transformTypeCheckPhases passiveVCGenPhases
    rcases options.vcgen <;> rfl
  obtain ⟨-, -, -, hlast, hall⟩ := h
  rw [← hmap, List.getLast?_map, Option.map_map] at ht
  rcases hr : records.getLast? with _ | r
  · simp [hr] at ht
  · simp only [hr, Option.map_some, Option.getD_some, Option.some.injEq, Function.comp_apply]
      at ht hlast
    have hp := (hall r (List.mem_of_getLast? hr)).2
    unfold PipelinePhase.Produces at hp
    rw [ht] at hp
    exact hlast ▸ typeCheckPhase_procLemmaNamesUnique hp

/-- **End-to-end soundness of a lifted counterexample on the production pipeline
    (`verify_counterexample_sound_pipeline`).**

    Under the premises `LiftPremises` for a run of the production phases
    `coreLinkedPhases options moreFns` on the program `p` with output program `pk` and
    carriers `links`, and a result pending with the solver's `valuation` for an obligation and
    link the linked extraction produced from `pk`, of which the result's obligation is the
    obligation without some definitions, the conclusion of
    `verify_counterexample_sound` holds with no premise about the levels of the run: the
    carriers are those of a chained run, the lift starts at the procedure of `pk` the link
    names (`ExtractBackLink.procName`), whose body is the link's entry, and when `pk` is
    contract-free, the outcome the lift reconstructs is valid for the target as rewritten along
    the pipeline, at the unit the first level lifts at.

    Premise beyond `LiftPremises`, about `p`: no two procedures or lemmas of `p` share a name
    (`Program.ProcLemmaNamesUnique`), as type checking makes them
    (`typeCheckPhase_procLemmaNamesUnique`). Every phase keeps them unique, so the procedure
    names of `pk` are unique.

    `p` is the program type checking returns, as for `coreLinkedPhases_levelsOKT`. -/
theorem verify_counterexample_sound_pipeline
    (p : Program) (options : VerifyOptions) (moreFns : @Lambda.Factory CoreLParams)
    (pk : Program) (links : LiftWorkBudget → List RuntimeBackLink) (w : LiftWorkBudget)
    (huniq : p.ProcLemmaNamesUnique)
    (factory : @Lambda.Factory CoreLParams) (π : String → Option Procedure)
    (result : VCResult) (valuation : RStore Expression)
    (link : ObligationExtraction.ExtractBackLink)
    (h : LiftPremises p (coreLinkedPhases options moreFns) pk links factory result valuation
      link) :
    (∃ records, RunRecords p (coreLinkedPhases options moreFns) pk (links w) records) ∧
      pk.bodyOf link.procName = link.entryStatements ∧
      (pk.ContractFree →
        ∀ o, (result.liftCounterexample factory π (links w) pk).reconstruction =
            .reconstructed o →
          ValidOutcomeOf (genuineFeasibleT π)
            (runtimeState result.target (some link.procName) (links w)).1
            ((runtimeUnits result.target (some link.procName) (links w)).headD
              (pk.unitBodyOf link.procName))
            o) := by
  obtain ⟨_, _, _, _, _, _, hrun⟩ := h.run
  obtain ⟨records, hrec, hmap⟩ := runTransformsWithBackLinks_records_phases _ _ _ _ _ _ _ _ _ _ hrun
  have hu := (coreLinkedPhases_procLemmaNamesUnique (hrec w) huniq).procNamesUnique
  obtain ⟨hrecs, hb, hv⟩ := verify_counterexample_sound_levelsT _ _ _ _ w _ π _ _ _ h hu
  exact ⟨hrecs, hb, fun hcf => hv hcf (coreLinkedPhases_levelsOKT π p options moreFns pk links w
    records (hrec w) hmap (fun _ => huniq.procNamesUnique) _ _ _)⟩

/-- **End-to-end soundness from the source program.**  `verify_counterexample_sound_pipeline`
    for the program `p` that a run of the leading phases up to type checking
    (`coreTypeCheckPhases options moreFns`), in order, produces from the source program `s`:
    the conclusion is about `p`, not `s`. Type checking, the last of those phases, makes the
    procedure and lemma names of `p` unique (`coreTypeCheckPhases_procLemmaNamesUnique`), so
    nothing is assumed of the names of `s`. -/
theorem verify_counterexample_sound_pipeline_of_source
    (s p : Program) (options : VerifyOptions) (moreFns : @Lambda.Factory CoreLParams)
    (w : LiftWorkBudget) (tcLinks : List RuntimeBackLink) (tcRecords : List PhaseRecord)
    (htc : RunRecords s (coreTypeCheckPhases options moreFns) p tcLinks tcRecords)
    (htcmap : tcRecords.map (·.phase) = coreTypeCheckPhases options moreFns)
    (pk : Program) (links : LiftWorkBudget → List RuntimeBackLink)
    (factory : @Lambda.Factory CoreLParams) (π : String → Option Procedure)
    (result : VCResult) (valuation : RStore Expression)
    (link : ObligationExtraction.ExtractBackLink)
    (h : LiftPremises p (coreLinkedPhases options moreFns) pk links factory result valuation
      link) :
    (∃ records, RunRecords p (coreLinkedPhases options moreFns) pk (links w) records) ∧
      pk.bodyOf link.procName = link.entryStatements ∧
      (pk.ContractFree →
        ∀ o, (result.liftCounterexample factory π (links w) pk).reconstruction =
            .reconstructed o →
          ValidOutcomeOf (genuineFeasibleT π)
            (runtimeState result.target (some link.procName) (links w)).1
            ((runtimeUnits result.target (some link.procName) (links w)).headD
              (pk.unitBodyOf link.procName))
            o) :=
  verify_counterexample_sound_pipeline p options moreFns pk links w
    (coreTypeCheckPhases_procLemmaNamesUnique htc htcmap) factory π result valuation link h

/-- **End-to-end soundness on the production pipeline at the factory extended at a zero
    divisor.**  `verify_counterexample_sound_pipeline` at the factory `extendDivZero F` the lift
    replays with, for a well-formed factory `F` none of whose constructors produces a Boolean:
    the extension is then well-formed with no Boolean constructor (`extendDivZero_wf`,
    `extendDivZero_constrsNotBool`), and the other premises of `LiftPremises` are taken as they
    are, at `extendDivZero F`. -/
theorem verify_counterexample_sound_pipeline_divZero
    (p : Program) (options : VerifyOptions) (moreFns : @Lambda.Factory CoreLParams)
    (pk : Program) (links : LiftWorkBudget → List RuntimeBackLink) (w : LiftWorkBudget)
    (huniq : p.ProcLemmaNamesUnique)
    (F : @Lambda.Factory CoreLParams) (hWF : Lambda.FactoryWF F)
    (hCB : Lambda.FactoryG.ConstrsNotBool F) (π : String → Option Procedure)
    (result : VCResult) (valuation : RStore Expression)
    (link : ObligationExtraction.ExtractBackLink)
    (hrun : ∃ s0 ctx pfx w st w', runTransformsWithBackLinks p
      (coreLinkedPhases options moreFns) s0 ctx pfx w = .ok (pk, st, links) w')
    (hpend : ∃ verdict lob, result.reconstruction =
      .pending (some (valuation, verdict, link, lob)))
    (hext : ∃ arr, ObligationExtraction.extractLinkedObligations pk = .ok arr ∧
      (result.liftObligation, link) ∈ arr.toList ∧
      DefinitionsRemoved result.liftObligation result.obligation)
    (hmb : ModelBinds link result.liftObligation (extendDivZero F) valuation)
    (hsc : ∀ env oracle,
      valuationToEnv (extendDivZero F) (PassiveUnit.forObligation link result.liftObligation)
          result.liftObligation link valuation = .ok (env, oracle) →
      WellScopedObl env.store.get link.entryStatements) :
    (∃ records, RunRecords p (coreLinkedPhases options moreFns) pk (links w) records) ∧
      pk.bodyOf link.procName = link.entryStatements ∧
      (pk.ContractFree →
        ∀ o, (result.liftCounterexample (extendDivZero F) π (links w) pk).reconstruction =
            .reconstructed o →
          ValidOutcomeOf (genuineFeasibleT π)
            (runtimeState result.target (some link.procName) (links w)).1
            ((runtimeUnits result.target (some link.procName) (links w)).headD
              (pk.unitBodyOf link.procName))
            o) :=
  verify_counterexample_sound_pipeline p options moreFns pk links w huniq _ π result valuation
    link
    ⟨hrun, extendDivZero_wf hWF, extendDivZero_constrsNotBool hCB, hpend, hext, hmb, hsc⟩

/-- The factory a result's counterexample is lifted with (`VCResult.anonFactory`) is
    well-formed when the factory it extends is. -/
private theorem VCResult.anonFactory_wf (r : VCResult) {F : @Lambda.Factory CoreLParams}
    (h : Lambda.FactoryWF F) : Lambda.FactoryWF (r.anonFactory F) := by
  unfold VCResult.anonFactory
  split
  · exact extendAnon_wf h _
  · exact h

/-- The factory a result pending with `valuation` is lifted with (`VCResult.anonFactory`) has
    no constructor producing a Boolean when the factory it extends has none and no anonymous
    value (`anonElems`) of a value of `valuation` has sort `bool`. -/
private theorem VCResult.anonFactory_constrsNotBool (r : VCResult) {F : @Lambda.Factory CoreLParams}
    (h : F.ConstrsNotBool) {valuation : RStore Expression}
    (hpend : ∃ verdict link lob, r.reconstruction = .pending (some (valuation, verdict, link, lob)))
    (hanon : ∀ n e, valuation n = some e → ∀ x ∈ anonElems e, x.2 ≠ .bool) :
    (r.anonFactory F).ConstrsNotBool := by
  obtain ⟨_, _, _, hp⟩ := hpend
  simp only [VCResult.anonFactory, hp]
  refine extendAnon_constrsNotBool h fun x hx => ?_
  obtain ⟨e, he, hxe⟩ := List.mem_flatMap.1 hx
  obtain ⟨n, -, hn⟩ := List.mem_filterMap.1 he
  exact hanon n e hn x hxe

/-- **End-to-end soundness on the production pipeline at the factory the verifier lifts
    with.**  `verify_counterexample_sound_pipeline` at the factory
    `result.anonFactory (extendDivZero F)`, the one `verify` lifts a result with a gated model
    with when nothing was probed (its lift factory `F` extended at a zero divisor, then with the
    anonymous values the valuation gives; `verify_counterexample_sound_pipeline_probes` with
    probes), for a well-formed factory `F` none of whose constructors produces a
    Boolean, when no anonymous value of a value of `valuation` has sort `bool`: the factory is
    then well-formed with no Boolean constructor (`VCResult.anonFactory_wf`,
    `VCResult.anonFactory_constrsNotBool`), and the other premises of `LiftPremises` are taken
    as they are, at that factory. -/
theorem verify_counterexample_sound_pipeline_lift
    (p : Program) (options : VerifyOptions) (moreFns : @Lambda.Factory CoreLParams)
    (pk : Program) (links : LiftWorkBudget → List RuntimeBackLink) (w : LiftWorkBudget)
    (huniq : p.ProcLemmaNamesUnique)
    (F : @Lambda.Factory CoreLParams) (hWF : Lambda.FactoryWF F)
    (hCB : Lambda.FactoryG.ConstrsNotBool F) (π : String → Option Procedure)
    (result : VCResult) (valuation : RStore Expression)
    (link : ObligationExtraction.ExtractBackLink)
    (hrun : ∃ s0 ctx pfx w st w', runTransformsWithBackLinks p
      (coreLinkedPhases options moreFns) s0 ctx pfx w = .ok (pk, st, links) w')
    (hpend : ∃ verdict lob, result.reconstruction =
      .pending (some (valuation, verdict, link, lob)))
    (hext : ∃ arr, ObligationExtraction.extractLinkedObligations pk = .ok arr ∧
      (result.liftObligation, link) ∈ arr.toList ∧
      DefinitionsRemoved result.liftObligation result.obligation)
    (hanon : ∀ n e, valuation n = some e → ∀ x ∈ anonElems e, x.2 ≠ .bool)
    (hmb : ModelBinds link result.liftObligation (result.anonFactory (extendDivZero F)) valuation)
    (hsc : ∀ env oracle,
      valuationToEnv (result.anonFactory (extendDivZero F))
          (PassiveUnit.forObligation link result.liftObligation)
          result.liftObligation link valuation = .ok (env, oracle) →
      WellScopedObl env.store.get link.entryStatements) :
    (∃ records, RunRecords p (coreLinkedPhases options moreFns) pk (links w) records) ∧
      pk.bodyOf link.procName = link.entryStatements ∧
      (pk.ContractFree →
        ∀ o, (result.liftCounterexample (result.anonFactory (extendDivZero F)) π (links w)
            pk).reconstruction = .reconstructed o →
          ValidOutcomeOf (genuineFeasibleT π)
            (runtimeState result.target (some link.procName) (links w)).1
            ((runtimeUnits result.target (some link.procName) (links w)).headD
              (pk.unitBodyOf link.procName))
            o) :=
  have hpend' := hpend.elim fun v h => h.elim fun l h => ⟨v, link, l, h⟩
  verify_counterexample_sound_pipeline p options moreFns pk links w huniq _ π result valuation
    link
    ⟨hrun, result.anonFactory_wf (extendDivZero_wf hWF),
      result.anonFactory_constrsNotBool (extendDivZero_constrsNotBool hCB) hpend' hanon, hpend,
      hext, hmb, hsc⟩

/-- **End-to-end soundness on the production pipeline at the factory the verifier lifts
    with, probes included.**  `verify_counterexample_sound_pipeline` at the factory
    `result.anonFactory (extendModelDivZero result.probeTable
    (extendProbes result.probeTable (extendDivZero F)))`, the one `verify` lifts a result with a
    gated model with: its lift factory `F` extended at a zero divisor, then with the values the
    gated check's model gives the probed applications (`extendProbes`), then with those values
    read first at an integer zero divisor (`extendModelDivZero`), then with the anonymous values
    the valuation gives. For a well-formed factory `F` none of whose constructors produces a
    Boolean, when no anonymous value of a value of `valuation` has sort `bool`, that factory is
    well-formed with no Boolean constructor (`extendDivZero_wf`, `extendProbes_wf`,
    `extendModelDivZero_wf`, `VCResult.anonFactory_wf` and their `constrsNotBool` counterparts),
    and the other premises of `LiftPremises` are taken as they are, at that factory. `ints` is
    `true` for the lift, and `false` for a lift that reads only the model's values
    (`CELInputs.modelOnlyDivZeroFactory`), which gives an integer division by zero no value where the
    table gives none.

    The validity concluded is relative to the interpretations of that factory: those of `F` that
    give the probed applications the table's values (`Interp.ofExtendProbes`,
    `Interp.extendProbes`), and, at an integer zero divisor, the value the table gives the operators
    tied to that one (`modelIntDivZeroValue`). `extendModelDivZero` acts only on two integer
    literals with a zero divisor (`modelDivZeroEval_eq_some`), and for every table the values the
    replay gives there are those of `replayOpInterp`, an operator interpretation that satisfies
    `DivShiftAsSMTLIB` and `RealsAsReal` and is the standard model's elsewhere
    (`replayDivZeroValue_eq_replayOpInterp`, `replayOpInterp_smtlib`, `replayOpInterp_agrees`).
    That an interpretation of the lift factory exists, satisfying the axioms of `F` and of the
    program, is not proved. It rests on the solver's `sat` answer to the
    probed query being sound, together with the whole-obligation check of `liftConfirmsOf`: the
    probed query declares every probed function with the axioms the query keeps for it, and the
    table is read only from the model of a `sat` answer; an axiom pruned from the query and not
    re-added is satisfied by the table only because, with a fact pruned, a failure is confirmed only
    when the model satisfies the whole extracted obligation (`liftConfirmsOf`). A route that
    confirms a probed result without that check has to establish the table's values itself.

    `p` is the program type checking returns, as for `coreLinkedPhases_levelsOKT`. -/
theorem verify_counterexample_sound_pipeline_probes
    (p : Program) (options : VerifyOptions) (moreFns : @Lambda.Factory CoreLParams)
    (pk : Program) (links : LiftWorkBudget → List RuntimeBackLink) (w : LiftWorkBudget)
    (huniq : p.ProcLemmaNamesUnique)
    (F : @Lambda.Factory CoreLParams) (ints : Bool) (hWF : Lambda.FactoryWF F)
    (hCB : Lambda.FactoryG.ConstrsNotBool F) (π : String → Option Procedure)
    (result : VCResult) (valuation : RStore Expression)
    (link : ObligationExtraction.ExtractBackLink)
    (hrun : ∃ s0 ctx pfx w st w', runTransformsWithBackLinks p
      (coreLinkedPhases options moreFns) s0 ctx pfx w = .ok (pk, st, links) w')
    (hpend : ∃ verdict lob, result.reconstruction =
      .pending (some (valuation, verdict, link, lob)))
    (hext : ∃ arr, ObligationExtraction.extractLinkedObligations pk = .ok arr ∧
      (result.liftObligation, link) ∈ arr.toList ∧
      DefinitionsRemoved result.liftObligation result.obligation)
    (hanon : ∀ n e, valuation n = some e → ∀ x ∈ anonElems e, x.2 ≠ .bool)
    (hmb : ModelBinds link result.liftObligation
      (result.anonFactory (extendModelDivZero result.probeTable
        (extendProbes result.probeTable (extendDivZero F ints)))) valuation)
    (hsc : ∀ env oracle,
      valuationToEnv (result.anonFactory (extendModelDivZero result.probeTable
          (extendProbes result.probeTable (extendDivZero F ints))))
          (PassiveUnit.forObligation link result.liftObligation)
          result.liftObligation link valuation = .ok (env, oracle) →
      WellScopedObl env.store.get link.entryStatements) :
    (∃ records, RunRecords p (coreLinkedPhases options moreFns) pk (links w) records) ∧
      pk.bodyOf link.procName = link.entryStatements ∧
      (pk.ContractFree →
        ∀ o, (result.liftCounterexample
            (result.anonFactory (extendModelDivZero result.probeTable
              (extendProbes result.probeTable (extendDivZero F ints)))) π
            (links w) pk).reconstruction = .reconstructed o →
          ValidOutcomeOf (genuineFeasibleT π)
            (runtimeState result.target (some link.procName) (links w)).1
            ((runtimeUnits result.target (some link.procName) (links w)).headD
              (pk.unitBodyOf link.procName))
            o) :=
  have hpend' := hpend.elim fun v h => h.elim fun l h => ⟨v, link, l, h⟩
  verify_counterexample_sound_pipeline p options moreFns pk links w huniq _ π result valuation
    link
    ⟨hrun, result.anonFactory_wf
        (extendModelDivZero_wf (extendProbes_wf (extendDivZero_wf hWF))),
      result.anonFactory_constrsNotBool
        (extendModelDivZero_constrsNotBool
          (extendProbes_constrsNotBool (extendDivZero_constrsNotBool hCB))) hpend' hanon, hpend,
      hext, hmb, hsc⟩

/-- **End-to-end soundness on the production pipeline at the factory the verifier lifts
    with, probes included, with datatype values in literals.**
    `verify_counterexample_sound_pipeline` at the factory `extendDataLits (result.anonFactory
    (extendModelDivZero result.probeTable (extendProbes result.probeTable (extendDivZero F))))`, the
    one `verify` lifts a result with a gated model with: the factory of
    `verify_counterexample_sound_pipeline_probes` with its map and sequence operations extended to
    compute on literals holding datatype values. The premises are those of
    `verify_counterexample_sound_pipeline_probes`; the lift factory is then well-formed with no
    Boolean constructor (`extendDataLits_wf`, `extendDataLits_constrsNotBool`), and the validity
    concluded is relative to the interpretations of that factory, as for
    `verify_counterexample_sound_pipeline_probes`. When nothing was probed
    (`result.probeTable = []`), `extendProbes` and `extendModelDivZero` return their factory
    unchanged, so the statement covers that lift factory too. -/
theorem verify_counterexample_sound_pipeline_probes_dataLits
    (p : Program) (options : VerifyOptions) (moreFns : @Lambda.Factory CoreLParams)
    (pk : Program) (links : LiftWorkBudget → List RuntimeBackLink) (w : LiftWorkBudget)
    (huniq : p.ProcLemmaNamesUnique)
    (F : @Lambda.Factory CoreLParams) (ints : Bool) (hWF : Lambda.FactoryWF F)
    (hCB : Lambda.FactoryG.ConstrsNotBool F) (π : String → Option Procedure)
    (result : VCResult) (valuation : RStore Expression)
    (link : ObligationExtraction.ExtractBackLink)
    (hrun : ∃ s0 ctx pfx w st w', runTransformsWithBackLinks p
      (coreLinkedPhases options moreFns) s0 ctx pfx w = .ok (pk, st, links) w')
    (hpend : ∃ verdict lob, result.reconstruction =
      .pending (some (valuation, verdict, link, lob)))
    (hext : ∃ arr, ObligationExtraction.extractLinkedObligations pk = .ok arr ∧
      (result.liftObligation, link) ∈ arr.toList ∧
      DefinitionsRemoved result.liftObligation result.obligation)
    (hanon : ∀ n e, valuation n = some e → ∀ x ∈ anonElems e, x.2 ≠ .bool)
    (hmb : ModelBinds link result.liftObligation
      (extendDataLits (result.anonFactory (extendModelDivZero result.probeTable
        (extendProbes result.probeTable (extendDivZero F ints)))))
      valuation)
    (hsc : ∀ env oracle,
      valuationToEnv
          (extendDataLits (result.anonFactory (extendModelDivZero result.probeTable
            (extendProbes result.probeTable (extendDivZero F ints)))))
          (PassiveUnit.forObligation link result.liftObligation)
          result.liftObligation link valuation = .ok (env, oracle) →
      WellScopedObl env.store.get link.entryStatements) :
    (∃ records, RunRecords p (coreLinkedPhases options moreFns) pk (links w) records) ∧
      pk.bodyOf link.procName = link.entryStatements ∧
      (pk.ContractFree →
        ∀ o, (result.liftCounterexample (extendDataLits
            (result.anonFactory (extendModelDivZero result.probeTable
              (extendProbes result.probeTable (extendDivZero F ints))))) π (links w)
            pk).reconstruction = .reconstructed o →
          ValidOutcomeOf (genuineFeasibleT π)
            (runtimeState result.target (some link.procName) (links w)).1
            ((runtimeUnits result.target (some link.procName) (links w)).headD
              (pk.unitBodyOf link.procName))
            o) :=
  have hpend' := hpend.elim fun v h => h.elim fun l h => ⟨v, link, l, h⟩
  verify_counterexample_sound_pipeline p options moreFns pk links w huniq _ π result valuation
    link
    ⟨hrun, extendDataLits_wf (result.anonFactory_wf
        (extendModelDivZero_wf (extendProbes_wf (extendDivZero_wf hWF)))),
      extendDataLits_constrsNotBool (result.anonFactory_constrsNotBool
        (extendModelDivZero_constrsNotBool
          (extendProbes_constrsNotBool (extendDivZero_constrsNotBool hCB))) hpend' hanon),
      hpend, hext, hmb, hsc⟩

/-! ## Obligation extraction with back-links -/

/-- **Extraction with back-links agrees with the linked extraction.**  On a program whose
    linked extraction succeeds, `extractVerifiedObligations` gives exactly the obligations of
    that extraction, each with its back-link. -/
theorem extractVerifiedObligations_eq_linked (p : Program)
    {linked : Array ObligationExtraction.LinkedObligation}
    (h : ObligationExtraction.extractLinkedObligations p = .ok linked) :
    extractVerifiedObligations p = .ok (linked.map fun (ob, l) => (ob, some l)) := by
  simp only [extractVerifiedObligations,
    ObligationExtraction.extractObligations_of_extractLinkedObligations p linked h, h, bind,
    Except.bind, Array.size_map, ↓reduceIte, pure, Except.pure, Array.zipWith_map_left,
    Array.zipWith_self]
  simp

/-- **Dropping the back-links gives the plain extraction.**  The obligations
    `extractVerifiedObligations` returns, without their back-links, are exactly the obligations
    `extractObligations` returns: an obligation that takes its linked counterpart agrees with
    it field by field, so it is the same obligation, and the extraction fails exactly when
    `extractObligations` fails. -/
theorem extractVerifiedObligations_fst (p : Program) :
    (extractVerifiedObligations p).map (·.map Prod.fst) =
      ObligationExtraction.extractObligations p := by
  unfold extractVerifiedObligations
  cases ObligationExtraction.extractObligations p with
  | error => rfl
  | ok obs =>
    simp only [bind, Except.bind]
    split
    · split
      · rename_i linked _ hsz
        simp only [pure, Except.pure, Except.map, Except.ok.injEq]
        apply Array.ext (by simp [hsz])
        intro i _ _
        simp only [Array.getElem_map, Array.getElem_zipWith]
        split
        · revert ‹_ ∧ _›
          cases linked[i].fst
          cases obs[i]
          rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
          rfl
        · rfl
      · simp [pure, Except.pure, Except.map, Array.map_map, Function.comp_def]
    · simp [pure, Except.pure, Except.map, Array.map_map, Function.comp_def]

/-- **The lift reads its factory only for a result with a gated model.**  When the property
    the reconstruction gates carries no model (`VCResult.hasGatedModel` is false), lifting a
    result gives the same result whatever factory the lift is given: no outcome can change
    the verdict, so the lift does not replay. -/
theorem liftCounterexample_factory_irrelevant (r : VCResult) (h : r.hasGatedModel = false)
    (F F' : @Lambda.Factory CoreLParams) (π : String → Option Procedure)
    (links : List RuntimeBackLink) (p : Program) :
    r.liftCounterexample F π links p = r.liftCounterexample F' π links p := by
  unfold VCResult.liftCounterexample
  split <;> simp [h]

/-- **The reconstruction does not read the source program's facts.**  The facts `verify` passes
    the lift (`VCResult.liftCounterexample`'s `facts`) decide only whether a `Fail` outcome
    confirms the counterexample (`liftConfirmsOf`): the reconstruction is the one the lift
    gives with none, which is the one the end-to-end theorems are about. -/
theorem liftCounterexample_reconstruction_facts (r : VCResult) (F : @Lambda.Factory CoreLParams)
    (π : String → Option Procedure) (links : List RuntimeBackLink) (p : Program)
    (facts : Std.HashSet String) :
    (r.liftCounterexample F π links p facts).reconstruction =
      (r.liftCounterexample F π links p).reconstruction := by
  unfold VCResult.liftCounterexample
  split <;> (try split) <;> rfl

/-- **The CFG lift with its reasons lifts as the plain one.** The outcome of
    `composeCFGLinksNoLink` is that of `CexLift.composeRuntime` through the same CFG back-links:
    what it records about where the lift stops is diagnostic only. -/
theorem composeCFGLinksNoLink_fst (target : CFGSourceReplay.CFGTarget)
    (π : String → Option Procedure) (links : List CFGBackLink)
    (initial : Imperative.CFGLift.BackLinkOutcome Expression Command) (procName : Option String) :
    (composeCFGLinksNoLink target π links initial procName).1 =
      CexLift.composeRuntime target π links initial procName := by
  unfold composeCFGLinksNoLink CexLift.composeRuntime
  generalize ((none : Option String), (none : Option String), false) = B
  generalize (initial, target, procName) = A
  induction links.reverse generalizing A B with
  | nil => rfl
  | cons _ _ ih => obtain ⟨_, _, _⟩ := B; exact ih _ _

/-- **The factory of a program's environment has no Boolean constructor.**  Building the
    evaluation environment of `program` (`buildEnv`, registering the program's datatypes
    and no other function) from a factory none of whose constructors produces a Boolean,
    when no datatype the program declares is named `bool`, gives an environment whose
    factory has no constructor producing a Boolean. -/
theorem buildEnv_constrsNotBool {options : VerifyOptions} {program : Program}
    {factory : @Lambda.Factory CoreLParams} {E : Env} {stats : Statistics}
    (hF : factory.ConstrsNotBool)
    (hname : ∀ b md, Decl.type (.data b) md ∈ program.decls → ∀ d ∈ b, d.name ≠ "bool")
    (h : buildEnv options program factory = .ok (E, stats)) : E.factory.ConstrsNotBool := by
  simp only [buildEnv, Lambda.LState.addFactory, Lambda.LState.updateFactoryM, bind, Except.bind,
    pure, Except.pure] at h
  split at h
  · cases h
  · rename_i F0 hF0
    split at h
    · cases h
    · rename_i E1 hE1
      simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      refine Env.addDatatypes_constrsNotBool ?_ (fun b hb d hd => ?_) hE1
      · split at hF0
        · cases hF0
        · rename_i v hv
          cases hF0
          exact Lambda.FactoryG.ConstrsNotBool.addFactory
            (fun _ hfn => absurd hfn (by simp [Lambda.LState.init, Lambda.EvalConfig.init,
              Lambda.FactoryG.default])) hF hv
      · obtain ⟨decl, hdecl, hb⟩ := List.mem_filterMap.mp hb
        split at hb
        · cases hb
          exact hname _ _ hdecl d hd
        · cases hb

/-- **The factory of a program's environment, with its functions, has no Boolean
    constructor.**  Building the evaluation environment of `program` (`buildEnv`, whether or
    not it registers the program's functions, as `verify` does for the factory it lifts
    counterexamples with) from a factory none of whose constructors produces a Boolean, when
    no datatype the program declares is named `bool` and no function the program declares
    (`Decl.funcs`) is a constructor whose output can be `bool`, gives an environment whose
    factory has no constructor producing a Boolean. -/
theorem buildEnv_constrsNotBool_funcs {options : VerifyOptions} {program : Program}
    {factory : @Lambda.Factory CoreLParams} {registerCustomFunctions : Bool} {E : Env}
    {stats : Statistics}
    (hF : factory.ConstrsNotBool)
    (hname : ∀ b md, Decl.type (.data b) md ∈ program.decls → ∀ d ∈ b, d.name ≠ "bool")
    (hfun : ∀ d ∈ program.decls, ∀ f ∈ d.funcs,
      f.isConstr = true → ∀ S, Lambda.LMonoTy.subst S f.output ≠ .bool)
    (h : buildEnv options program factory registerCustomFunctions = .ok (E, stats)) :
    E.factory.ConstrsNotBool := by
  have hinv : ∀ {α : Type} (l : List α) (f : α → Env → Except Strata.Message (ForInStep Env)),
      (∀ a ∈ l, ∀ s s', s.factory.ConstrsNotBool → f a s = .ok s' →
        ∃ b, s' = .yield b ∧ b.factory.ConstrsNotBool) →
      ∀ s s', s.factory.ConstrsNotBool → forIn l s f = .ok s' → s'.factory.ConstrsNotBool := by
    intro α l f hf
    induction l <;> intro s s' hs h <;>
      simp only [List.forIn_nil, List.forIn_cons, Except.bind_is_ok, Except.pure_is_ok] at h <;>
      grind
  simp only [buildEnv, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i F0 hF0
  split at h
  · cases h
  rename_i E1 hE1
  have h1 : E1.factory.ConstrsNotBool := buildEnv_constrsNotBool hF hname (options := options)
    (by simp only [buildEnv, bind, Except.bind, pure, Except.pure, hF0, hE1,
      Bool.false_eq_true, ↓reduceIte]; rfl)
  split at h
  · split at h
    · cases h
    rename_i E2 hE2
    cases h
    refine hinv _ _ (fun d hd s s' hs hs' => ?_) _ _ h1 hE2
    have hfn := hfun d hd
    split at hs'
    · split at hs' <;> cases hs'
      refine ⟨_, rfl, Env.addFactoryFunc_constrsNotBool hs ?_ ‹_›⟩
      exact hfn _ (List.mem_singleton_self _)
    · split at hs'
      · cases hs'
      split at hs' <;> cases hs'
      refine ⟨_, rfl, hinv _ _ (fun f hf s s' hs hs' => ?_) _ _ hs ‹_›⟩
      split at hs' <;> cases hs'
      refine ⟨_, rfl, Env.addFactoryFunc_constrsNotBool hs ?_ ‹_›⟩
      exact hfn _ hf
    all_goals exact ⟨_, (Except.ok.inj hs').symm, hs⟩
  · cases h
    exact h1

/-- `failGate` never gives `sat` when it is given a reason to demote. -/
private theorem failGate_demoted (b c : Bool) (r : SMT.Result) (w : String)
    (m : Imperative.SMT.Model Expression.Ident) :
    failGate b c r (some w) ≠ .sat m := by
  cases r <;> simp [failGate]

/-- **A replay outside a callee's contract is not reported failing.**  When the lift of
    `result` ends in a `Fail` outcome `o` whose claim `(c, f)` the contract guard rejects
    (`contractGuardHolds` is `false` at the target the lift reaches, `runtimeState`), the
    property the lift gates (`gatedProperty`) is not `sat` in the outcome
    `VCResult.liftCheckedWithin` reports: the guard's reason (`VCResult.contractDemotion?`)
    reaches the reconstruction gate, which demotes a `sat` (`reconstructionGate`). The guard
    runs with the steps the lift leaves. -/
theorem VCResult.liftCheckedWithin_gated_not_sat (result : VCResult)
    (factory : @Lambda.Factory CoreLParams) (π : String → Option Procedure)
    (links : List RuntimeBackLink) (oblProgram : Program) (facts : Std.HashSet String)
    (lemmas : LemmaCheck)
    {o : BackLinkOutcome Expression Command} {v : RStore Expression} {verdict}
    {link : ObligationExtraction.ExtractBackLink} {lob : ProofObligation Expression}
    {c : CexA Expression Command} {f : Nat} {vo : VCOutcome}
    {m : Imperative.SMT.Model Expression.Ident}
    (hl : (result.liftCounterexample factory π links oblProgram facts).reconstruction =
      .reconstructed o)
    (hfail : o.isFail = true)
    (hp : result.reconstruction = .pending (some (v, verdict, link, lob)))
    (hcl : o.claim = .confirmed c f)
    (hg : @contractGuardHolds
        ⟨(result.liftCounterexample factory π links oblProgram facts).liftStageWorkLeft⟩ π
      (runtimeState (.assert ⟨result.obligation.label, result.obligation.metadata⟩)
        (some link.procName) links).1 f c = false)
    (hout : (result.liftCheckedWithin factory π links oblProgram facts lemmas true).outcome =
      .ok vo) :
    gatedProperty result.obligation.property vo ≠ .sat m := by
  have hd : (result.contractDemotion? π true links o
      (result.liftCounterexample factory π links oblProgram facts).liftStageWorkLeft).isSome := by
    simp only [VCResult.contractDemotion?, hp, hcl, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    split <;> simp_all [contractGuardHolds]
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hd
  simp only [VCResult.liftCheckedWithin, hl, hfail] at hout
  simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hout
  rcases hr : result.outcome with _ | o₀ <;>
    cases h1 : result.liftDemotion? links lemmas
      (result.liftCounterexample factory π links oblProgram facts).liftFuelCheck <;>
    simp only [HOrElse.hOrElse, OrElse.orElse,
      Option.orElse, h1, Except.map, hr, Except.ok.injEq, reduceCtorEq] at hout <;>
    subst hout <;> by_cases hc : result.obligation.property = .cover <;>
    simp only [gatedProperty, hc, BEq.rfl, ↓reduceIte, applyReconstructionVerdict,
      applyFailVerdict, beq_iff_eq] <;>
    apply failGate_demoted

/-- **Demoting a result only demotes.** `VCResult.demoteSat` keeps the result's obligation, and
    turns the check its lift gates (`gatedProperty`) from `sat` into `unknown` with the same
    model; every other outcome, a solver error included, is unchanged. -/
theorem VCResult.demoteSat_gated (r : VCResult) (why : String) :
    (r.demoteSat why).obligation = r.obligation ∧
    (r.demoteSat why).outcome.map (gatedProperty r.obligation.property) =
      r.outcome.map fun o => match gatedProperty r.obligation.property o with
        | .sat m => .unknown (some m)
        | g => g := by
  unfold VCResult.demoteSat
  rcases hr : r.outcome with e | o
  · simp [Except.map, hr]
  · rcases hg : gatedProperty r.obligation.property o <;>
      by_cases hc : r.obligation.property = .cover <;> simp_all [Except.map, gatedProperty]

/-- **The recursive-definition rule only demotes.** `VCResults.demoteUnprovedTermination` maps
    each result of a run to itself or to its demotion `VCResult.demoteSat` for the reason
    `recTerminationDemotion`, so it never makes a check `sat` (`VCResult.demoteSat_gated`). -/
theorem VCResults.demoteUnprovedTermination_only_demotes (mode : CELMode) (p : Program)
    (rs : VCResults) :
    ∃ f : VCResult → VCResult, (∀ r, f r = r ∨ f r = r.demoteSat recTerminationDemotion) ∧
      rs.demoteUnprovedTermination mode p = rs.map f := by
  unfold VCResults.demoteUnprovedTermination
  split
  · exact ⟨id, fun _ => .inl rfl, (Array.map_id rs).symm⟩
  dsimp only
  split
  · exact ⟨id, fun _ => .inl rfl, (Array.map_id rs).symm⟩
  exact ⟨_, fun r => by split <;> simp, rfl⟩

/-! ## The message-only fields of a `VCResult`: `failedParts`, `failedPartResults`, `callSites` -/

/-- The parts' results a line lists are a message: they leave whether it passes unchanged. -/
theorem VCResult.isSuccess_failedPartResults (r : VCResult)
    (ps : List (String × Except VCError VCOutcome × LExprModel)) :
    { r with failedPartResults := ps }.isSuccess = r.isSuccess := by
  unfold VCResult.isSuccess; rfl

/-- The parts' results a line lists leave the assertion it is for unchanged. -/
theorem VCResult.assertId_failedPartResults (r : VCResult)
    (ps : List (String × Except VCError VCOutcome × LExprModel)) :
    { r with failedPartResults := ps }.assertId = r.assertId := by
  unfold VCResult.assertId; rfl

/-- The parts a line names are a message: they leave whether it passes unchanged. -/
theorem VCResult.isSuccess_failedParts (r : VCResult) (ps : List String) :
    { r with failedParts := ps }.isSuccess = r.isSuccess := by
  unfold VCResult.isSuccess; rfl

/-- The parts a line names leave the assertion it is for unchanged. -/
theorem VCResult.assertId_failedParts (r : VCResult) (ps : List String) :
    { r with failedParts := ps }.assertId = r.assertId := by
  unfold VCResult.assertId; rfl

/-- The call sites a line lists are a message: they leave whether it passes unchanged. -/
theorem VCResult.isSuccess_callSites (r : VCResult) (cs : List Strata.FileRange) :
    { r with callSites := cs }.isSuccess = r.isSuccess := by
  unfold VCResult.isSuccess; rfl

/-- The call sites a line lists leave the assertion it is for unchanged. -/
theorem VCResult.assertId_callSites (r : VCResult) (cs : List Strata.FileRange) :
    { r with callSites := cs }.assertId = r.assertId := by
  unfold VCResult.assertId; rfl

/-- The checks a line stands for are a message: they leave whether it passes unchanged. -/
theorem VCResult.isSuccess_memberIds (r : VCResult) (ms : List (Imperative.AssertId Expression)) :
    { r with memberIds := ms }.isSuccess = r.isSuccess := by
  unfold VCResult.isSuccess; rfl

/-- The checks a line stands for leave the assertion it is for unchanged. -/
theorem VCResult.assertId_memberIds (r : VCResult) (ms : List (Imperative.AssertId Expression)) :
    { r with memberIds := ms }.assertId = r.assertId := by
  unfold VCResult.assertId; rfl

/-- Erasing a command's metadata after tagging it gives the command with its metadata erased:
    tagging (`Command.tagged`) changes only metadata. -/
private theorem Command.eraseMetaData_tagged (tag : Bool) (k : Nat) (c : Command) :
    Command.eraseMetaData (Command.tagged tag k c) = Command.eraseMetaData c := by
  rcases c with ⟨_ | _ | _ | _ | _⟩ | _ <;> rfl

/-- Mapping `g` over the results of a `StateM Nat` run of `xs.mapM f`, from any start state,
    gives `xs.map h`, when `g` of the result of `f x` is `h x` from every state, for each `x` of `xs`. -/
private theorem mapM_run_fst_map {α β γ : Type} {f : α → StateM Nat β} {g : β → γ}
    {h : α → γ} : ∀ (xs : List α), (∀ x ∈ xs, ∀ k, g ((f x).run k).1 = h x) →
      ∀ k, (((xs.mapM f).run k).1).map g = xs.map h
  | [], _, _ => rfl
  | x :: xs, hx, k => by
    rw [List.mapM_cons]
    show g ((f x).run k).1 :: ((xs.mapM f).run ((f x).run k).2).1.map g = _
    rw [hx x (.head _) k, mapM_run_fst_map xs (fun y hy => hx y (.tail _ hy))]; rfl

/-- Erasing a statement's metadata after tagging it (`Statement.tagged`), from any start
    number `k`, gives the statement with its metadata erased: tagging changes only metadata. -/
private theorem Statement.eraseMetaData_tagged (s : Statement) (k : Nat) :
    Statement.eraseMetaData ((Statement.tagged s).run k).1 = Statement.eraseMetaData s := by
  match s with
  | .cmd c =>
    rw [Statement.tagged, Statement.eraseMetaData]
    show Statement.eraseMetaData (.cmd (Command.tagged true k c)) = _
    rw [Statement.eraseMetaData, Command.eraseMetaData_tagged]
  | .block l b md =>
    rw [Statement.tagged, Statement.eraseMetaData]
    show Statement.eraseMetaData
      (.block l ((b.mapM Statement.tagged).run (k + 1)).1 (MetaData.tagged true k md)) = _
    rw [Statement.eraseMetaData, mapM_run_fst_map b (fun s hs => Statement.eraseMetaData_tagged s)]
  | .ite c t e md =>
    rw [Statement.tagged, Statement.eraseMetaData]
    show Statement.eraseMetaData (.ite c ((t.mapM Statement.tagged).run (k + 1)).1
      ((e.mapM Statement.tagged).run ((t.mapM Statement.tagged).run (k + 1)).2).1
      (MetaData.tagged true k md)) = _
    rw [Statement.eraseMetaData, mapM_run_fst_map t (fun s hs => Statement.eraseMetaData_tagged s),
      mapM_run_fst_map e (fun s hs => Statement.eraseMetaData_tagged s)]
  | .loop g m invs b md =>
    rw [Statement.tagged, Statement.eraseMetaData]
    show Statement.eraseMetaData
      (.loop g m invs ((b.mapM Statement.tagged).run (k + 1)).1 (MetaData.tagged true k md)) = _
    rw [Statement.eraseMetaData, mapM_run_fst_map b (fun s hs => Statement.eraseMetaData_tagged s)]
  | .exit l md =>
    rw [Statement.tagged, Statement.eraseMetaData]
    show Statement.eraseMetaData (.exit l (MetaData.tagged true k md)) = _
    rw [Statement.eraseMetaData]
termination_by s
decreasing_by
  all_goals
    have hsz := List.sizeOf_lt_of_mem hs
    simp only [Imperative.Stmt.block.sizeOf_spec, Imperative.Stmt.ite.sizeOf_spec,
      Imperative.Stmt.loop.sizeOf_spec]
    omega

/-- Erasing the statement metadata of a declaration after tagging it (`Decl.tagged`), from any
    start number `k`, gives the declaration with its statement metadata erased. -/
private theorem Decl.eraseStatementMetaData_tagged (d : Decl) (k : Nat) :
    Decl.eraseStatementMetaData ((Decl.tagged d).run k).1 = Decl.eraseStatementMetaData d := by
  match d with
  | .proc q md =>
    match h : q.body with
    | .structured ss o =>
      simp only [Decl.tagged, Decl.eraseStatementMetaData, h]
      show Decl.eraseStatementMetaData
        (.proc { q with body := .structured ((ss.mapM Statement.tagged).run k).1 o } md) = _
      simp only [Decl.eraseStatementMetaData,
        mapM_run_fst_map ss (fun s _ => Statement.eraseMetaData_tagged s)]
    | .cfg g o =>
      simp [Decl.tagged, Decl.eraseStatementMetaData, h, StateT.run, pure, StateT.pure,
        Function.comp_def, Command.eraseMetaData_tagged]
    | .abstract =>
      simp only [Decl.tagged, h]
      show Decl.eraseStatementMetaData (.proc q md) = _
      rfl
  | .type .. | .ax .. | .lemma .. | .distinct .. | .func .. | .recFuncBlock .. => rfl

/-- Tagging (`Program.tagStatements`) changes only the metadata of statements and commands: the
    program and its tagged form are the same program once that metadata is erased
    (`Program.eraseStatementMetaData`). -/
theorem Program.eraseStatementMetaData_tagStatements (p : Program) :
    Program.eraseStatementMetaData p.tagStatements = Program.eraseStatementMetaData p := by
  simp only [Program.eraseStatementMetaData, Program.tagStatements, StateT.run']
  congr 1
  exact mapM_run_fst_map p.decls (fun d _ => Decl.eraseStatementMetaData_tagged d) 0

/-- **In the verification pipeline, the phases between ascription erasure and `termCheck` keep
    recursive blocks.** The phase list (`transformPipelinePhases`) is a prefix, the
    type-checking phase, the desugaring of `assert`s, the ascription-erasing phase, phases `mid`
    that keep recursive blocks (`PipelinePhase.KeepsRecBlocks`), `termCheck`, and the rest. -/
theorem transformPipelinePhases_termCheck_segment (options : VerifyOptions)
    (moreFns : Lambda.Factory CoreLParams) :
    ∃ pre mid post, transformPipelinePhases options moreFns =
      pre ++ unchangedLabelCexLink (typeCheckPipelinePhase options (moreFns := moreFns)) ::
        unchangedLabelCexLink desugarAssertsPipelinePhase ::
        unchangedLabelCexLink eraseAscriptionsPipelinePhase ::
          (mid ++ termCheckCexLink termCheckPipelinePhase :: post) ∧
      ∀ pp ∈ mid, pp.KeepsRecBlocks := by
  refine ⟨[],
    (procedureFilterPhases options).1.map filterProceduresCexLink ++
      (if options.vcgen matches .symexec _ then [] else
        [unchangedLabelCexLink (ProgramFact.assertPhase .noCFGBodies)]) ++
      (if options.vcgen matches .symexec _ then [unchangedLabelCexLink cfgLoopElimPipelinePhase]
        else []) ++ [callElimCexLink callElimPipelinePhase],
    [precondElimCexLink (precondElimPipelinePhase options.effectiveContractWF),
      unchangedLabelCexLink seqTotalizePipelinePhase] ++
      (procedureFilterPhases options).2.map filterProceduresCexLink ++
      [insertLoopInvCexLink insertLoopInvariantAssertsPipelinePhase,
       loopElimCexLink loopElimPipelinePhase], ?_, ?_⟩
  · simp only [transformPipelinePhases, transformTypeCheckPhases, transformLinkedPhases]
    split <;> simp_all
  · intro pp hpp
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hpp
    rcases hpp with ((⟨q, hq, rfl⟩ | hpp) | hpp) | rfl
    · unfold procedureFilterPhases at hq
      split at hq <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact filterProceduresPhase_keepsRecBlocks _ _
    · split at hpp <;>
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false] at hpp
      subst hpp
      exact assertFactPhase_keepsRecBlocks _ _
    · split at hpp <;>
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false] at hpp
      subst hpp
      exact cfgLoopElimPhase_keepsRecBlocks
    · exact callElimPhase_keepsRecBlocks

/-! ## The probed check under `CELMode.gating` -/

/-- A result that does not take a probed check (`VCResult.takesProbedCheck`) is left as it is. -/
private theorem VCResult.withProbedCheck_of_not_takes (r : VCResult) (c : ProbedCheck)
    (h : r.takesProbedCheck c = false) : r.withProbedCheck c = r := by
  simp [VCResult.withProbedCheck, h]

/-- A probed check whose gated answer carries no model (`ProbedCheck.gatedHasModel`): `unsat`,
    `unknown` without a model, an `err` answer, or an error outcome, leaves the result as it
    is. -/
theorem VCResult.withProbedCheck_of_not_gatedHasModel (r : VCResult) (c : ProbedCheck)
    (h : c.gatedHasModel r.obligation.property = false) : r.withProbedCheck c = r :=
  r.withProbedCheck_of_not_takes c (by simp [VCResult.takesProbedCheck, h])

/-- The outcome of a result that takes a probed check (`VCResult.takesProbedCheck`): both checks
    answered, the probed one answered the gated check with a model, and the result's gated answer
    is the probed one, its other answer its own. -/
private theorem VCResult.withProbedCheck_outcome (r : VCResult) (c : ProbedCheck)
    (ht : r.takesProbedCheck c = true) :
    ∃ o o', r.outcome = .ok o ∧ c.outcome = .ok o' ∧
      (gatedProperty r.obligation.property o').model?.isSome ∧
      (r.withProbedCheck c).outcome =
        .ok (if r.obligation.property == .cover
          then { o with satisfiabilityProperty := o'.satisfiabilityProperty }
          else { o with validityProperty := o'.validityProperty }) := by
  have ht' := ht
  simp only [VCResult.takesProbedCheck, Bool.and_eq_true, Bool.not_eq_true'] at ht'
  obtain ⟨⟨hr, hs⟩, _⟩ := ht'
  unfold ProbedCheck.gatedHasModel at hs
  cases hro : r.outcome with
  | error _ => simp [hro] at hr
  | ok o =>
    cases hco : c.outcome with
    | error _ => simp [hco] at hs
    | ok o' =>
      simp only [hco] at hs
      refine ⟨o, o', rfl, rfl, hs, ?_⟩
      simp [VCResult.withProbedCheck, ht, hro, hco]

/-- A probed check changes neither the obligation of a result nor its check mode, and its
    outcome is either the result's own or one whose gated answer is the probed one, which has a
    model. -/
theorem VCResult.withProbedCheck_gatedHasModel (r : VCResult) (c : ProbedCheck) :
    (r.withProbedCheck c).obligation = r.obligation ∧
    (r.withProbedCheck c).checkMode = r.checkMode ∧
    ((r.withProbedCheck c).outcome = r.outcome ∨
      ∃ o, (r.withProbedCheck c).outcome = .ok o ∧
        (gatedProperty r.obligation.property o).model?.isSome) := by
  refine ⟨by unfold VCResult.withProbedCheck; split <;> rfl,
    by unfold VCResult.withProbedCheck; split <;> rfl, ?_⟩
  cases ht : r.takesProbedCheck c
  · exact .inl (by rw [r.withProbedCheck_of_not_takes c ht])
  · obtain ⟨o, o', _, _, hs, hout⟩ := r.withProbedCheck_outcome c ht
    refine .inr ⟨_, hout, ?_⟩
    unfold gatedProperty at hs ⊢
    by_cases hc : r.obligation.property == .cover <;> simp_all

/-- A probed check reads no more than the result it replaces the gated answer of: the
    obligation and check mode stay, and a result that passes deductively (`isSuccess`, validity
    `unsat`) after the probed check passed before it. A cover passes on satisfiability
    (`VCResult.passes`), which the probed check can change, so a cover can go from not passing
    to passing. -/
theorem VCResult.withProbedCheck_readsNoMore (r : VCResult) (c : ProbedCheck) :
    (r.withProbedCheck c).obligation = r.obligation ∧
    (r.withProbedCheck c).checkMode = r.checkMode ∧
    ((r.withProbedCheck c).isSuccess = true → r.isSuccess = true) := by
  obtain ⟨hob, hcm, _⟩ := r.withProbedCheck_gatedHasModel c
  refine ⟨hob, hcm, fun hsucc => ?_⟩
  cases ht : r.takesProbedCheck c
  · rwa [r.withProbedCheck_of_not_takes c ht] at hsucc
  · obtain ⟨o, o', hro, _, hs, hout⟩ := r.withProbedCheck_outcome c ht
    unfold VCResult.isSuccess at hsucc ⊢
    rw [hout] at hsucc
    rw [hro]
    unfold gatedProperty at hs
    by_cases hc : r.obligation.property == .cover
    · simp only [hc, ↓reduceIte] at hsucc
      exact hsucc
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hsucc hs
      simp only [VCOutcome.isPass] at hsucc
      split at hsucc
      · rename_i heq; rw [heq] at hs; simp [SMT.Result.model?] at hs
      · simp at hsucc

/-- The raw result the pipeline keeps after a probed check (`VCResult.afterProbedCheck`) is the
    first one or that one with the probed check (`VCResult.withProbedCheck`). -/
theorem VCResult.afterProbedCheck_fst (report : VCResult → VCResult) (raw r : VCResult)
    (c : ProbedCheck) :
    (VCResult.afterProbedCheck report raw r c).1 = raw ∨
      (VCResult.afterProbedCheck report raw r c).1 = raw.withProbedCheck c := by
  unfold VCResult.afterProbedCheck
  split
  · exact .inl rfl
  · simp only []
    split
    · exact .inr rfl
    · exact .inl rfl

end -- public section

end Core
