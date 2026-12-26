/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PipelineUnitChain
public import Strata.Languages.Core.PipelinePhaseProps
public import Strata.Languages.Core.ProcedureUnitProps
import all Strata.Languages.Core.PipelinePhase
import all Strata.Languages.Core.RuntimeCompositionProof
import all Strata.Languages.Core.Counterexample.BackLinkExact
import all Strata.Languages.Core.PipelineUnitChain
import all Strata.DL.Imperative.Counterexample.RunProps
import all Strata.DL.Imperative.Counterexample.BackLinkProps
import Strata.DL.Imperative.Counterexample.Tactics

open Imperative.StmtLift hiding CexValidity
open Core.StmtLift

/-! # Per-level validity of the runtime pipeline

A level of the runtime pipeline is valid at its unit pair (`LinkPreservesAt`: the link,
read as a targeted link, preserves counterexample validity along the forward map sending
exactly its input unit to the next level's input unit).  This file gives the per-level
sufficient conditions and the end-to-end statement built from them.

Key theorems:

* `composeRuntimeBackLinks_sound_levels` — if every level is valid at its unit pair
  (`LevelsOK`), a producer outcome valid at the final unit composes to an outcome valid at
  the first level's unit;
* `linkPreservesAt_of_any` — a link valid for any forward map is valid at every pair;
* `linkPreservesAt_of_map` — a link valid along a phase's own unit map `U` is valid at a
  pair related by `U`;
* `unitStep_eq_some` — the forward map `unitStep a b` relates only `a` to `b`;
* `composeRuntimeBackLinks_sound_levelsT` — end-to-end soundness when every level's link
  is valid at its unit pair for the target the runtime fold lifts it for (`LevelsOKT`);
* `levelsOKT_of_levelsOK` — validity for every target (`LevelsOK`) implies it;
* `levelOKT_of_stable` — a level of a phase whose carrier does not rename procedures and that
  keeps the units of the procedures it keeps (up to a map) is valid for the lifted target
  whatever the levels below. -/

namespace Core

open Imperative

public section

/-! ## Units of a program -/

/-- In a contract-free program (`Program.ContractFree`: no procedure has a precondition or
    a postcondition, as in every obligation program), the unit of a procedure is its
    structured body. -/
theorem Program.unitBodyOf_of_contractFree {p : Program} (h : p.ContractFree) (n : String) :
    p.unitBodyOf n = p.bodyOf n := by
  unfold Program.unitBodyOf Program.bodyOf
  have hdecl : ∀ d ∈ p.decls, Decl.unitNamed n d = Decl.bodyNamed n d := fun d hd => by
    rcases d with _ | _ | _ | ⟨q, a⟩ | _ <;> simp only [Decl.unitNamed, Decl.bodyNamed, beq_iff_eq]
    grind [WPObl.procPassive_emptySpec, Program.ContractFree]
  generalize p.decls = l at hdecl
  induction l <;> grind

/-! ## Validity at a unit pair -/

/-- The forward map `unitStep a b` relates only `a` to `b`. -/
theorem unitStep_eq_some {a b st st' : List Statement} (h : unitStep a b st = some st') :
    st = a ∧ st' = b :=
  CexLift.unitStep_eq_some h

/-- The targeted reading of a linked carrier at the procedure name `procName` builds the
    back-link at a target `t` by instantiating its builder at `t`, `procName` and `π`, and
    maps targets by its `upstreamTarget` at `procName`. -/
theorem toTargeted_linked (π : String → Option Procedure)
    (build : Target → Option String → (String → Option Procedure) →
      BackLink Expression Command Command)
    (sourceUnit : Target → Option String → List (Stmt Expression Command))
    (upstreamTarget : Target → Option String → Target) (procName : Option String) :
    (RuntimeBackLink.linked build sourceUnit upstreamTarget).toTargeted π procName =
      { build := fun t => build t procName π, upstream := fun t => upstreamTarget t procName } :=
    (rfl)

/-- A link that, read as a targeted link at any procedure name, preserves counterexample
    validity along a forward map `T` is valid at every unit pair `T` relates
    (`LinkPreservesAt`). -/
theorem linkPreservesAt_of_map {π : String → Option Procedure} {link : RuntimeBackLink}
    {T : List Statement → Option (List Statement)} {a b : List Statement}
    (h : ∀ procName, TargetedBackLinkPreserves π T (link.toTargeted π procName))
    (hab : T a = some b) : LinkPreservesAt π link a b := by
  intro procName t st st' hst o ho
  obtain ⟨rfl, rfl⟩ := unitStep_eq_some hst
  exact h procName t st st' hab o ho

/-- A link that, read as a targeted link at any procedure name, preserves counterexample
    validity along every forward map is valid at every unit pair (`LinkPreservesAt`). -/
theorem linkPreservesAt_of_any {π : String → Option Procedure} {link : RuntimeBackLink}
    (h : ∀ T procName, TargetedBackLinkPreserves π T (link.toTargeted π procName))
    (a b : List Statement) : LinkPreservesAt π link a b := h _

/-- An unavailable phase (one that stops lifting with the empty outcome) is valid at every
    unit pair (`LinkPreservesAt`). -/
theorem linkPreservesAt_unavailable (π : String → Option Procedure) (phase : String)
    (a b : List Statement) : LinkPreservesAt π (.unavailable phase) a b :=
  toTargeted_unavailable_preserves π phase _

/-- A linked phase with the identity target map is valid at a unit pair `(a, b)`
    (`LinkPreservesAt`) as soon as each of its back-links, instantiated at a target `t` and
    a procedure name `n`, lifts every outcome valid for `t` at `b` to one valid for `t` at
    `a`. -/
theorem linkPreservesAt_linked_id (π : String → Option Procedure)
    (build : Target → Option String → (String → Option Procedure) →
      BackLink Expression Command Command)
    (sourceUnit : Target → Option String → List (Stmt Expression Command))
    {a b : List Statement} (h : ∀ n t, BackLinkPreservesT π t t (unitStep a b) (build t n π)) :
    LinkPreservesAt π (.linked build sourceUnit fun t _ => t) a b := h

/-- Recording a phase's input and output programs in its carrier
    (`RuntimeBackLink.withPrograms`) does not change its validity at a unit pair
    (`LinkPreservesAt`). -/
theorem linkPreservesAt_withPrograms (π : String → Option Procedure) (link : RuntimeBackLink)
    (input output : Program) (a b : List Statement) :
    LinkPreservesAt π (link.withPrograms input output) a b ↔ LinkPreservesAt π link a b := by
  cases link <;> exact Iff.rfl

/-! ## Monotonicity of untargeted preservation in the forward map -/

/-- An empty-unit-guarded link only needs its unguarded preservation at non-empty units:
    if every pair `T'` relates with a non-empty input is related by `T`, preservation of
    counterexample validity (`BackLinkPreserves`) by `link` along `T` gives preservation by
    `link.guardEmptyUnit` (which returns the empty outcome at the empty unit) along `T'`. -/
theorem guardEmptyUnit_preserves_of_nonempty {π : String → Option Procedure}
    {t : AssertId Expression} {T T' : List Statement → Option (List Statement)}
    {link : BackLink Expression Command Command} (h : BackLinkPreserves π t T link)
    (hT : ∀ st st', T' st = some st' → st ≠ [] → T st = some st') :
    BackLinkPreserves π t T' link.guardEmptyUnit := fun st st' hT' o ho => by
  simp only [BackLink.guardEmptyUnit, CexLift.BackLink.guardEmptyUnit,
    CexLift.LiftUnit.isEmpty_list]
  split
  · exact validOutcome_empty ..
  · rename_i hne
    exact h _ _ (hT _ _ hT' (by simpa using hne)) _ ho

/-! ## The chain of levels -/

/-- **End-to-end soundness from per-level validity.**  If every runtime link is valid at
    its unit pair (`LevelsOK`) — its input unit as the runtime fold computes it
    (`runtimeUnits`), and the next level's input unit (the producer's unit `st'` after the
    last level) — then a producer outcome valid at `st'` (`ValidOutcomeOf (genuineFeasibleT π)`:
    each counterexample it claims for the target is a genuine, feasible one at that unit)
    composes to an outcome valid at the first level's unit, for the target as rewritten
    along the pipeline. -/
theorem composeRuntimeBackLinks_sound_levels (π : String → Option Procedure)
    (links : List RuntimeBackLink) (target : Target) (procName0 : Option String)
    (st' : List Statement)
    (h : LevelsOK π st' links (runtimeUnits target procName0 links))
    (producer : BackLinkOutcome Expression Command)
    (hproducer : ValidOutcomeOf (genuineFeasibleT π) target st' producer) :
    ValidOutcomeOf (genuineFeasibleT π) (runtimeState target procName0 links).1
      ((runtimeUnits target procName0 links).headD st')
      (composeRuntimeBackLinks target π links producer procName0) :=
  CexLift.composeRuntime_sound_levels π links target procName0 st' h producer hproducer

/-! ## Links recorded from a run of the phases -/

/-- A recorded carrier (`PhaseRecord.link`) of a linked phase that supplies no unit of
    its own (`sourceUnit` empty everywhere) is linked with the same target map, and lifts at
    the unit `Program.sourceUnitFor` picks in the recorded input and output
    programs for the name from below, passed as no name when the output does not declare it
    (`RuntimeBackLink.withPrograms`).  The hypothesis is there because `withPrograms`
    recomputes the unit from the programs: the recorded carrier lifts at the unit the phase
    meant exactly when the phase supplies no unit of its own, and no phase supplies one. -/
theorem PhaseRecord.link_linked [LiftWorkBudget] (r : PhaseRecord)
    (build : Target → Option String → (String → Option Procedure) →
      BackLink Expression Command Command)
    (sourceUnit : Target → Option String → List (Stmt Expression Command))
    (upstreamTarget : Target → Option String → Target)
    (h : r.phase.buildBackLink r.input r.output = .linked build sourceUnit upstreamTarget)
    (hsu : ∀ t below, sourceUnit t below = []) :
    ∃ build', r.link = .linked build' (fun t below =>
      (r.input.sourceUnitFor r.output t (below.filter r.output.hasProc)).1)
      upstreamTarget := by
  simp only [PhaseRecord.link, h, RuntimeBackLink.withPrograms, CexLift.RuntimeLink.buildWhere, hsu,
    List.isEmpty_nil, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- Recording a carrier with its programs (`RuntimeBackLink.withPrograms`) keeps its target
    map. -/
private theorem RuntimeBackLink.upstream_withPrograms (link : RuntimeBackLink)
    (input output : Program) : (link.withPrograms input output).upstream = link.upstream := by
  cases link <;> rfl

/-- The recorded carrier of a phase `pp` (`PhaseRecord.link`) is valid at `(a, b)` for the
    target `t` and procedure name `n` when the link of `pp` with the recorded programs is, under
    every share, and the links of `pp` under the instance's share and under no steps have the
    same target map. -/
theorem PhaseRecord.link_preservesAtT [LiftWorkBudget] {π : String → Option Procedure}
    {r : PhaseRecord} {pp : PipelinePhase} {t : Target} {n : Option String}
    {a b : List Statement} (hr : r.phase = pp)
    (hup : (pp.buildBackLink r.input r.output).upstream =
      (@PipelinePhase.buildBackLink pp ⟨0⟩ r.input r.output).upstream)
    (h : ∀ w : LiftWorkBudget, LinkPreservesAtT π
      ((@PipelinePhase.buildBackLink pp w r.input r.output).withPrograms r.input r.output)
      t n a b) :
    LinkPreservesAtT π r.link t n a b := by
  subst hr
  exact CexLift.linkPreservesAtT_buildWhere
    (by simp only [RuntimeBackLink.upstream_withPrograms, hup]) (h _) (h ⟨0⟩)

/-- **End-to-end soundness from per-level validity for the lifted target.**  If every
    runtime link is valid at its unit pair for the target and procedure name the fold lifts
    it for (`LevelsOKT`), a producer outcome valid for `target` at `st'`
    (`ValidOutcomeOf (genuineFeasibleT π)`: the head of its chain, if any, is at the top of the
    unit, every chain element is well-formed, and its claim, if any, is genuine and feasible
    for the target) composes to an outcome valid at the first level's unit, for the target as
    rewritten along the pipeline. -/
theorem composeRuntimeBackLinks_sound_levelsT (π : String → Option Procedure)
    (target : Target) (procName0 : Option String) (st' : List Statement) :
    ∀ (links : List RuntimeBackLink), LevelsOKT π st' target procName0 links →
    ∀ (producer : BackLinkOutcome Expression Command),
      ValidOutcomeOf (genuineFeasibleT π) target st' producer →
      ValidOutcomeOf (genuineFeasibleT π) (runtimeState target procName0 links).1
        ((runtimeUnits target procName0 links).headD st')
        (composeRuntimeBackLinks target π links producer procName0) :=
  CexLift.composeRuntime_sound_levelsT π target procName0 st'

/-- A link valid at the unit pair `(a, b)` for every target and procedure name
    (`LinkPreservesAt`) is valid there for any one target `t` and name `n`
    (`LinkPreservesAtT`). -/
private theorem linkPreservesAtT_of_linkPreservesAt {π : String → Option Procedure}
    {link : RuntimeBackLink} {a b : List Statement} (h : LinkPreservesAt π link a b)
    (t : Target) (n : Option String) : LinkPreservesAtT π link t n a b :=
  h n t

/-- If every level's link is valid for every target at the unit pairs `runtimeUnits`
    computes (`LevelsOK`), every level's link is valid for the target the runtime fold
    lifts it for (`LevelsOKT`). -/
theorem levelsOKT_of_levelsOK (π : String → Option Procedure) (last : List Statement)
    (target : Target) (procName0 : Option String) :
    ∀ links, LevelsOK π last links (runtimeUnits target procName0 links) →
      LevelsOKT π last target procName0 links :=
  CexLift.levelsOKT_of_levelsOK π last target procName0

/-- If the link of the phase `pp`, recorded with any input and output programs, is valid
    for every target at every unit pair under every share, and its target map does not depend
    on the share, the link of a record of `pp` is valid for any target and procedure name at any
    unit pair. -/
theorem levelOKT_of_any [LiftWorkBudget] {π : String → Option Procedure} {r : PhaseRecord}
    {pp : PipelinePhase}
    (hr : r.phase = pp)
    (hup : ∀ input output, (pp.buildBackLink input output).upstream =
      (@PipelinePhase.buildBackLink pp ⟨0⟩ input output).upstream)
    (h : ∀ (w : LiftWorkBudget) input output a b, LinkPreservesAt π
      ((@PipelinePhase.buildBackLink pp w input output).withPrograms input output) a b)
    (t : Target) (n : Option String) (a b : List Statement) :
    LinkPreservesAtT π r.link t n a b :=
  PhaseRecord.link_preservesAtT hr (hup _ _) (h · _ _ _ _ n t)

/-- **A unit-mapping level is valid for the lifted target.**  Let the recorded phase `r`
    map the unit of every procedure it keeps by `F`, have a carrier that does not rename
    procedures (not `linkedRenaming`) and, where linked, supplies no unit of its own (its
    `sourceUnit` is empty everywhere, so the recorded carrier lifts at the unit
    `Program.sourceUnitFor` picks), and let its link be valid at a pair `(a, b)` for
    every target that is not a declaration check whenever `b` is `F a` or `a` is empty, and
    at every pair for a declaration check.  If the next recorded phase is linked, supplies
    no unit of its own (its `sourceUnit` is empty everywhere, as `PhaseRecord.link_linked`
    needs) and its target rewrite keeps a declaration check, `r`'s level is valid for the
    target the runtime fold lifts it for, whatever the levels below. -/
theorem levelOKT_of_stable [LiftWorkBudget] (π : String → Option Procedure) (r next : PhaseRecord)
    (F : List Statement → List Statement)
    (hunit : ∀ m, r.input.hasProc m = true → r.output.hasProc m = true →
      r.output.decls.findSome? (Decl.unitNamed m) =
        (r.input.decls.findSome? (Decl.unitNamed m)).map F)
    (hgen : ∀ m, r.input.hasProc m = false → r.output.hasProc m = true →
      F ((r.output.decls.findSome? (Decl.unitNamed m)).getD []) =
        (r.output.decls.findSome? (Decl.unitNamed m)).getD [])
    (hkeep : ∀ b su up rn, r.phase.buildBackLink r.input r.output ≠ .linkedRenaming b su up rn)
    (hrsu : ∀ b su up, r.phase.buildBackLink r.input r.output = .linked b su up →
      ∀ t below, su t below = [])
    (hlink : ∀ t n a b, ((∀ id, t ≠ .declCheck id) → a ≠ [] → b = F a) →
      LinkPreservesAtT π r.link t n a b)
    (hchain : r.output = next.input)
    (build : Target → Option String → (String → Option Procedure) →
      BackLink Expression Command Command)
    (sourceUnit : Target → Option String → List Statement)
    (up : Target → Option String → Target)
    (hnext : next.phase.buildBackLink next.input next.output = .linked build sourceUnit up)
    (hsu : ∀ t below, sourceUnit t below = [])
    (hup : ∀ id n, up (.declCheck id) n = .declCheck id)
    (rest : List RuntimeBackLink) (target : Target) (procName0 : Option String)
    (last : List Statement) :
    LinkPreservesAtT π r.link (runtimeState target procName0 (next.link :: rest)).1
      (runtimeState target procName0 (next.link :: rest)).2
      ((runtimeUnits target procName0 (r.link :: next.link :: rest)).headD [])
      ((runtimeUnits target procName0 (next.link :: rest)).headD last) := by
  have hrl : r.link = ((r.phase.buildBackLink r.input r.output).withPrograms r.input
      r.output).buildWhere r.replaysAt.test
      ((@PipelinePhase.buildBackLink r.phase ⟨0⟩ r.input r.output).withPrograms r.input r.output) :=
    rfl
  obtain ⟨build', hb'⟩ := PhaseRecord.link_linked next _ _ _ hnext hsu
  rw [hb']
  rcases hr : r.phase.buildBackLink r.input r.output with ⟨b0, su0, up0⟩ | ⟨b0, su0, up0, rn0⟩ | ph
  · obtain rfl : su0 = fun _ _ => [] := funext fun t => funext (hrsu _ _ _ hr t)
    rw [hrl, hr]
    simp only [RuntimeBackLink.withPrograms, CexLift.RuntimeLink.buildWhere, CexLift.runtimeUnits,
      CexLift.runtimeState, List.headD_cons]
    generalize CexLift.runtimeState target procName0 rest = st
    obtain ⟨t1, s1⟩ := st
    have h := hlink
    rw [hrl, hr] at h
    apply h
    intro hnd hne
    dsimp only at hnd hne ⊢
    have hd1 : ∀ id, t1 ≠ .declCheck id := by
      rintro id rfl
      exact hnd id (hup id s1)
    rw [← hchain] at hne ⊢
    have hb := sourceUnitFor_fst r.output next.output _ hd1 (s1.filter next.output.hasProc)
    rw [sourceUnitFor_snd _ _ hd1] at hb
    have hs := sourceUnitFor_stable (O' := next.output) F hunit hgen _ hnd s1
    rw [sourceUnitFor_fst _ _ _ hnd, sourceUnitFor_snd _ _ hnd] at hne hs ⊢
    by_cases he : (r.output.sourceUnitFor next.output t1 (s1.filter next.output.hasProc)).1.isEmpty
    · simp [he] at hne
    · rcases s1 with _ | m
      · simp_all
      · cases hO : next.output.hasProc m <;> simp_all [Option.filter_some]
  · exact absurd hr (hkeep _ _ _ _)
  · rw [hrl, hr]
    exact linkPreservesAtT_of_linkPreservesAt (linkPreservesAt_unavailable _ _ _ _) _ _

/-- A record whose phase is linked with no unit of its own (the default empty
    `sourceUnit`), on every pair of programs, has a linked carrier whose `sourceUnit` is
    empty everywhere. -/
theorem PhaseRecord.sourceUnit_nil_of [LiftWorkBudget] {next : PhaseRecord} {pp : PipelinePhase}
    (h : next.phase = pp)
    (hpp : ∀ input output, ∃ build up, pp.buildBackLink input output = .linked build
      (fun _ _ => []) up) :
    ∀ b su up, next.phase.buildBackLink next.input next.output = .linked b su up →
      ∀ t n, su t n = [] := by
  intro b su up hb t n
  obtain ⟨_, _, he⟩ := hpp next.input next.output
  rw [← h, hb] at he
  cases he
  rfl

/-- A record whose phase is linked with a target rewrite keeping declaration checks, on
    every pair of programs, keeps declaration checks. -/
theorem PhaseRecord.KeepsDeclCheck.of [LiftWorkBudget] {next : PhaseRecord} {pp : PipelinePhase}
    (h : next.phase = pp)
    (hpp : ∀ input output, ∃ build sourceUnit up, pp.buildBackLink input output =
      .linked build sourceUnit up ∧ ∀ id n, up (.declCheck id) n = .declCheck id) :
    next.KeepsDeclCheck := by
  rw [PhaseRecord.KeepsDeclCheck, h]
  exact hpp next.input next.output

/-- For a procedure `proc` of `p` with structured body `ss` that is the only procedure of
    its name, `p.bodyOf` of that name is `ss`. -/
theorem Program.bodyOf_of_mem {p : Program} {proc : Procedure}
    {md : Imperative.MetaData Expression}
    {ss : List Statement} (hmem : Decl.proc proc md ∈ p.decls)
    (hb : proc.body = .structured ss opq)
    (huniq : (p.decls.filter (Decl.isProcNamed proc.header.name.1)).length ≤ 1) :
    p.bodyOf proc.header.name.1 = ss := by
  have hfilt : .proc proc md ∈ p.decls.filter (Decl.isProcNamed proc.header.name.1) :=
    List.mem_filter.2 ⟨hmem, by simp!⟩
  rw [Program.bodyOf,
    ← List.findSome?_filter _ (Decl.isProcNamed proc.header.name.1) (fun x _ => ?_)]
  · generalize p.decls.filter _ = l at hfilt huniq
    rcases l with _ | ⟨d, _ | ⟨d', l⟩⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, List.length_cons, List.length_nil,
        Nat.zero_add, Std.le_refl, Nat.reduceLeDiff] at hfilt huniq
    subst hfilt
    simp! [hb]
  · rcases x with _ | _ <;> grind [Decl.isProcNamed, Decl.bodyNamed]

end -- public section

end Core
