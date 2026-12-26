/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.ProcedureWiseLift
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.StateFnsLocalFacts
public import Strata.Transform.FilterProcedures
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.GroundAnnotsFacts
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.DatatypeFnsApartKept
import Strata.Languages.Core.Analysis.WPPipelineSoundness.QSortBinSearch
import Strata.Languages.Core.Analysis.WPPipelineSoundness.InternalNamesSubset
import Strata.Languages.Core.NameSetsProps
import all Strata.Transform.FilterProcedures
import all Strata.Transform.MonomorphizeFunctions
import all Strata.Languages.Core.PipelinePhase
import all Strata.Transform.CoreTransform
import all Strata.Transform.Simplify
import Strata.Languages.Core.ProgramProps
import all Strata.Languages.Core.Program
import all Strata.Languages.Core.Procedure
import all Strata.DL.Imperative.Procedure
import all Strata.Util.ListUtils
import all Strata.Languages.Core.Identifiers
import Strata.DL.Imperative.StmtCFGCallSemanticsProps
import Strata.DL.Imperative.CFGSemanticsProps
import Strata.DL.Imperative.StmtSemanticsProps
import Strata.Languages.Core.ProcedureProps
import Strata.Languages.Core.Typing.Props.ProgramTypeProps
import Strata.Languages.Core.StatementProps
import Strata.Languages.Core.ProgramFactProps

/-! # Soundness of the `--procedures` filters

A run of `filterProceduresPipelinePhase` keeps the state's factory and name generator, caches a
call graph (`filter_caches`) and drops procedures and lemmas from the program, keeping the rest
in order (`filter_runs`); a lemma is kept or dropped by its name. Among procedures with distinct
names (`Base.procNamesNodup`), the output's lookup is the input's wherever it finds a procedure,
the declarations before a kept procedure and their runtime factory and axioms are the input's,
and the declarations entry raises the input's events less the assertions of dropped lemmas. On
call-free programs this carries every kept procedure's contract back
(`filter_routes_callFree`); a procedure's contract and the free preconditions of reached calls
also carry forward, since every run of the output is a run of the input (`evalCommandE_mono`).
Every fact of the invariant other than the call-graph cache and the typing of the program is
stated declaration by declaration or over the runtime factory of a prefix, so a filter keeps it.
The program stays well typed when every kept procedure finds each callee in the output as in the
input (`programWellTyped_filter`), which holds when it calls nothing.

## Key definitions

- `filterKeepDecl`: the declarations a run keeps.

## Key theorems

- `filter_runs`, `filter_runs_trusted`, `filter_caches`, `filter_routes_callFree`.
- `identPrefixesCovered_filter`: dropping declarations keeps the record of the claimed prefixes
  covering the internal names.
- `Base.filterT`, `ProcModelsExpand.filter`, `filter_post_typed`, `filter_post_totalized`.
- `contractTripleOver_filter_forward`, `freeRequiresHold_filter`.
- `programWellTyped_filter`, `TypedOverState.filter`: dropping procedures and lemmas keeps the
  program well typed when the kept procedures find their callees as in the input.
- `filterKeepsListed_holds`: `FilterKeepsListed`.
- `filterProceduresSecond_holds`: `FilterProceduresSecondSound`.
-/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Imperative

/-- The call graph a filter run reads: the one cached in the state, else the program's. -/
@[expose] def filterCG (s : Transform.CoreTransformState) (p : Program) : CallGraph :=
  match s.cachedAnalyses.callGraph with
  | .some cg => cg
  | .none => p.toProcedureCG

/-- Whether `n` is among the target procedures and their callees in `cg`, by binary search in
    the sorted list, as the filter decides it. -/
@[expose] def filterNeeded (cg : CallGraph) (targetProcs : List String) (n : String) : Bool :=
  ((targetProcs ++ cg.getAllCalleesClosure targetProcs).uniq.toArray.qsort (· < ·)).binSearch n
    (· < ·) |>.isSome

/-- Whether the filter keeps a procedure: it is needed, or it is a generated well-formedness
    procedure a needed procedure lists. -/
@[expose] def filterKeepProc (cg : CallGraph) (prog : Program) (targetProcs : List String)
    (q : Procedure) (md : Imperative.MetaData Expression) : Bool :=
  let isNeeded (p : Procedure) := filterNeeded cg targetProcs (CoreIdent.toPretty p.header.name)
  let listedByNeeded := Std.HashSet.ofList <| prog.decls.flatMap fun
    | .proc p _ =>
      if isNeeded p then p.header.lemmas.filter (Procedure.isWFProcName p.header.name.name)
      else []
    | _ => []
  isNeeded q || (listedByNeeded.contains q.header.name.name && Procedure.isMarkedWFProc md)

/-- Whether the filter keeps the lemma named `name` with metadata `md` as a goal of its own: a
    kept procedure or a target function lists it, it is marked as a termination refusal, or
    unlisted lemmas are kept and no procedure lists it. -/
@[expose] def filterKeepGoalLemma (cg : CallGraph) (prog : Program) (targetProcs : List String)
    (keepUnlistedLemmas : Bool) (name : String) (md : Imperative.MetaData Expression) : Bool :=
  let procLemmas := prog.decls.flatMap fun | .proc p _ => p.header.lemmas | _ => []
  let funcLemmas (f : Function) := if targetProcs.contains f.name.name then f.lemmas else []
  let keptLemmas := prog.decls.flatMap fun
    | .proc p md => if filterKeepProc cg prog targetProcs p md then p.header.lemmas else []
    | .func f _ => funcLemmas f
    | .recFuncBlock fs _ => fs.flatMap funcLemmas
    | _ => []
  keptLemmas.contains name || md.isTerminationRefusal ||
    (keepUnlistedLemmas && !procLemmas.contains name)

/-- Whether the filter keeps the lemma named `name` with metadata `md`: as a goal of its own
    (`filterKeepGoalLemma`), or as a termination check of a recursive function the kept
    declarations reach (`FilterProcedures.reachedRecFunctions`). -/
@[expose] def filterKeepLemma (cg : CallGraph) (prog : Program) (targetProcs : List String)
    (keepUnlistedLemmas : Bool) (name : String) (md : Imperative.MetaData Expression) : Bool :=
  let reachedRecFns := FilterProcedures.reachedRecFunctions prog
    (filterKeepProc cg prog targetProcs) (filterKeepGoalLemma cg prog targetProcs keepUnlistedLemmas)
  filterKeepGoalLemma cg prog targetProcs keepUnlistedLemmas name md ||
    match md.terminationObligation? with
    | some (f, _, _) => reachedRecFns.contains f
    | none => false

/-- **The declarations a filter run keeps**: procedures and lemmas as decided above, every
    other declaration. -/
@[expose] def filterKeepDecl (cg : CallGraph) (prog : Program) (targetProcs : List String)
    (keepUnlistedLemmas : Bool) : Decl → Bool
  | .proc q md => filterKeepProc cg prog targetProcs q md
  | .lemma l md => filterKeepLemma cg prog targetProcs keepUnlistedLemmas l.name md
  | _ => true

/-- **What a filter run does**: it keeps the state's factory and name generator, and its output
    is the input with the declarations `filterKeepDecl` keeps. -/
theorem filter_runs {ps : List String} {k : Bool} {s s' : Transform.CoreTransformState}
    {p p' : Program} (h : (filterProceduresPipelinePhase ps k).Runs s p s' p') :
    s'.factory = s.factory ∧ s'.genState = s.genState ∧
      p' = { p with decls := p.decls.filter (filterKeepDecl (filterCG s p) p ps k) } := by
  obtain ⟨b, h⟩ := h
  refine ⟨(congrArg (·.2.factory) h).symm, (congrArg (·.2.genState) h).symm, ?_⟩
  exact (congrArg (fun r => match r.1 with | .ok (_, q) => q | .error _ => p) h).symm

/-- A run of the procedure filter keeps the state's trust in the recorded prefixes. -/
theorem filter_runs_trusted {ps : List String} {k : Bool} {s s' : Transform.CoreTransformState}
    {p p' : Program} (h : (filterProceduresPipelinePhase ps k).Runs s p s' p') :
    s'.identPrefixesTrusted = s.identPrefixesTrusted :=
  (congrArg (·.2.identPrefixesTrusted) h.choose_spec).symm

/-- The declarations `K` drops are procedures and lemmas. -/
@[expose] def DropsOnlyProcsLemmas (K : Decl → Bool) : Prop :=
  ∀ d, K d = Bool.false → (∃ q md, d = .proc q md) ∨ ∃ l md, d = .lemma l md

/-- The procedure filter drops only procedures and lemmas. -/
theorem filterKeepDecl_drops (cg : CallGraph) (prog : Program) (ps : List String) (k : Bool) :
    DropsOnlyProcsLemmas (filterKeepDecl cg prog ps k) := by
  intro d h
  cases d <;> simp_all [filterKeepDecl]

/-- Dropping procedures and lemmas keeps the runtime factory. -/
private theorem runtimeFactoryOf_filter {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K)
    (base : Lambda.Factory CoreLParams) (ds : List Decl) :
    runtimeFactoryOf base (ds.filter K) = runtimeFactoryOf base ds := by
  unfold runtimeFactoryOf
  induction ds generalizing base with
  | nil => rfl
  | cons d ds ih =>
    by_cases hd : K d = Bool.true
    · simp only [List.filter_cons, hd, ite_true, List.foldl_cons]
      exact ih _
    · rcases hK d (by simpa using hd) with ⟨q, md, rfl⟩ | ⟨l, md, rfl⟩ <;>
        simp only [List.filter_cons, hd, List.foldl_cons] <;> exact ih base

/-- `runtimeFactoryOf_filter`, as the fold the contract triples read. -/
theorem foldl_addToRuntimeFactory_filter {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K)
    (base : Lambda.Factory CoreLParams) (ds : List Decl) :
    (ds.filter K).foldl Decl.addToRuntimeFactory base = ds.foldl Decl.addToRuntimeFactory base :=
  runtimeFactoryOf_filter hK base ds

/-- `d` is a procedure named `n`. -/
@[expose] def IsProcNamed (n : String) : Decl → Prop
  | .proc q _ => q.header.name.name = n
  | _ => False

/-- When the filter keeps every procedure named `n`, it keeps the first one. -/
theorem find?_filter {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K) {n : String}
    {ds : List Decl} (hn : ∀ d ∈ ds, IsProcNamed n d → K d = Bool.true) :
    Program.find?.go .proc ⟨n, ()⟩ (ds.filter K) = Program.find?.go .proc ⟨n, ()⟩ ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have ih' := ih fun d' hd' => hn d' (List.mem_cons_of_mem _ hd')
    by_cases hd : K d = Bool.true
    · simp only [List.filter_cons, hd, ite_true, Program.find?.go, ih']
    · simp only [List.filter_cons, hd, Bool.false_eq_true, ite_false, ih']
      rcases hK d (by simpa using hd) with ⟨q, md, rfl⟩ | ⟨l, md, rfl⟩
      · have hq : q.header.name.name ≠ n := fun h => hd (hn _ List.mem_cons_self h)
        simp only [Program.find?.go, Decl.kind, Decl.name]
        refine (ite_eq_right_iff.2 fun hc => absurd hc ?_).symm
        simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        exact fun _ h => hq (h ▸ rfl)
      · simp [Program.find?.go, Decl.kind]

/-- When the filter keeps every procedure named `n`, the declarations before it are filtered. -/
theorem declsBeforeProcedure_filter {K : Decl → Bool} {n : String} {p : Program}
    (hn : ∀ d ∈ p.decls, IsProcNamed n d → K d = Bool.true) :
    ({ p with decls := p.decls.filter K } : Program).declsBeforeProcedure n =
      (p.declsBeforeProcedure n).filter K := by
  unfold Program.declsBeforeProcedure
  simp only
  generalize p.decls = ds at hn
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have ih' := ih fun d' hd' => hn d' (List.mem_cons_of_mem _ hd')
    by_cases hd : IsProcNamed n d
    · have hk := hn d List.mem_cons_self hd
      rcases d with _ | _ | _ | _ | ⟨q, md⟩ | _ | _ <;> simp_all [IsProcNamed]
    · by_cases hk : K d = Bool.true <;>
        rcases d with _ | _ | _ | _ | ⟨q, md⟩ | _ | _ <;> simp_all [IsProcNamed]

/-- The events a run of the declarations kept by a lemma filter raises: those whose checks
    carry the name and metadata of a kept lemma. -/
@[expose] def keptEvent (keepName : String → Imperative.MetaData Expression → Bool) :
    Event Expression → Bool
  | .check c => keepName c.label c.metadata
  | .assert _ | .assume _ | .cover _ => Bool.true

/-- The configuration of a run over the declarations `K` keeps. -/
@[expose] def declsCfgFilter (K : Decl → Bool) : DeclsCfg → DeclsCfg
  | .run ρ ds => .run ρ (ds.filter K)
  | .terminal ρ => .terminal ρ

/-- The events of a declaration, restricted to those of kept lemmas: all of them for a
    declaration `K` keeps, none for one it drops. -/
private theorem declEvents_filter {K : Decl → Bool}
    {keepName : String → Imperative.MetaData Expression → Bool}
    (hK : DropsOnlyProcsLemmas K) (hL : ∀ l md, K (.lemma l md) = keepName l.name md)
    (ρ : Imperative.Env Expression) (d : Decl) :
    (declEvents ρ d).filter (keptEvent keepName) = if K d then declEvents ρ d else [] := by
  by_cases hd : K d = Bool.true
  · simp only [hd, ↓reduceIte]
    cases d <;> simp_all only [declEvents, declAssumes, declArg, lemmaEvent,
      List.map_nil, List.map_cons, List.filter_nil, List.filter_eq_self, List.mem_cons,
      List.not_mem_nil, or_false, keptEvent, implies_true, List.mem_ite_nil_right, List.map_map,
      List.mem_map, Function.comp_apply, Prod.exists, forall_exists_index, and_imp]
    all_goals first | (split <;> simp_all [keptEvent]) | (rintro _ _ _ _ rfl; rfl)
  · simp only [hd]
    rcases hK d (by simpa using hd) with ⟨q, md, rfl⟩ | ⟨l, md, rfl⟩
    · simp [declEvents, declAssumes]
    · simp only [declEvents]
      split <;> simp_all [keptEvent, lemmaEvent, declArg]

/-- A check a declaration raises is the check of a lemma, under its name and metadata. -/
private theorem declEvents_check {ρ : Imperative.Env Expression} {d : Decl}
    {e : EventArg Expression}
    (h : .check e ∈ declEvents ρ d) :
    ∃ l md, d = .lemma l md ∧ e.label = l.name ∧ e.metadata = md := by
  cases d <;> simp_all [declEvents, declAssumes, lemmaEvent, declArg]

/-- A run from the end of the declarations raises no event. -/
private theorem declsRun_terminal {k : Nat} {ρ : Imperative.Env Expression} {t : List (Event Expression)}
    {c : DeclsCfg} (h : ReflTransTraceN DeclsStep k (.terminal ρ) t c) : t = [] := by
  cases k with
  | zero => exact h.2
  | succ k =>
    rcases h with ⟨-, rfl⟩ | ⟨_, _, _, hs, -, -⟩
    · rfl
    · cases hs

/-- A run over declarations gives a run over those `K` keeps, which drops procedures and lemmas
    and keeps a lemma by its name and metadata, raising the events of the kept lemmas; every
    check of the run is the check of a lemma of the declarations, under its name and
    metadata. -/
private theorem declsRun_filter {K : Decl → Bool}
    {keepName : String → Imperative.MetaData Expression → Bool}
    (hK : DropsOnlyProcsLemmas K) (hL : ∀ l md, K (.lemma l md) = keepName l.name md) :
    ∀ {k c t c'}, ReflTransTraceN DeclsStep k c t c' →
      (∃ k' c'', ReflTransTraceN DeclsStep k' (declsCfgFilter K c)
        (t.filter (keptEvent keepName)) c'') ∧
      ∀ e, .check e ∈ t → ∀ ρ ds, c = .run ρ ds →
        ∃ l md, Decl.lemma l md ∈ ds ∧ e.label = l.name ∧ e.metadata = md := by
  intro k
  induction k with
  | zero =>
    rintro c t c' ⟨rfl, rfl⟩
    exact ⟨⟨0, _, rfl, rfl⟩, by simp⟩
  | succ k ih =>
    rintro c t c' (⟨rfl, rfl⟩ | ⟨e, y, rest, hs, hrest, rfl⟩)
    · exact ⟨⟨0, _, rfl, rfl⟩, by simp⟩
    obtain ⟨⟨k', c'', hr⟩, hm⟩ := ih hrest
    cases hs with
    | @decl ρ d ds =>
      refine ⟨?_, fun e he ρ' ds' hc => ?_⟩
      · rw [List.filter_append, declEvents_filter hK hL]
        by_cases hd : K d = Bool.true
        · simp only [declsCfgFilter, List.filter_cons, hd, ite_true] at hr ⊢
          exact ⟨k' + 1, c'', .inr ⟨_, _, _, .decl, hr, rfl⟩⟩
        · simp only [declsCfgFilter, List.filter_cons, hd, Bool.false_eq_true, ite_false,
            List.nil_append] at hr ⊢
          exact ⟨k', c'', hr⟩
      · cases hc
        rcases List.mem_append.1 he with he | he
        · obtain ⟨l, md, rfl, h1, h2⟩ := declEvents_check he
          exact ⟨l, md, List.mem_cons_self, h1, h2⟩
        · obtain ⟨l, md, hl, h1, h2⟩ := hm e he _ _ rfl
          exact ⟨l, md, List.mem_cons_of_mem _ hl, h1, h2⟩
    | done =>
      cases declsRun_terminal hrest
      exact ⟨⟨k' + 1, c'', .inr ⟨_, _, _, .done, hr, rfl⟩⟩, by simp⟩

/-- Dropping from a trace checks the validity predicate does not select keeps validity:
    when every event of `t` that `G` drops is a check `keep` does not select, the validity
    of the selected assertions of `t.filter G` gives theirs in `t`. -/
private theorem assertionsValidFromP_of_filter {I : ConditionInterp Expression}
    {keep : EventArg Expression → Prop} {G : Event Expression → Bool} :
    ∀ {acc t : Trace Expression},
      (∀ e ∈ t, G e = Bool.false → ∃ c, e = .check c ∧ ¬ keep c) →
      Trace.AssertionsValidFromP Expression I keep acc (t.filter G) →
      Trace.AssertionsValidFromP Expression I keep acc t := by
  intro acc t
  induction t generalizing acc with
  | nil => exact fun _ _ => trivial
  | cons e t ih =>
    intro hG hv
    have hG' := fun e' he' => hG e' (List.mem_cons_of_mem _ he')
    by_cases he : G e = Bool.true
    · simp only [List.filter_cons, he, ↓reduceIte] at hv
      cases e with
      | assume c => exact ih hG' hv
      | assert c => exact ⟨hv.1, ih hG' hv.2⟩
      | check c => exact ⟨hv.1, ih hG' hv.2⟩
      | cover c => exact ih hG' hv
    · simp only [List.filter_cons, he] at hv
      obtain ⟨c, rfl, hc⟩ := hG _ List.mem_cons_self (by simpa using he)
      exact ⟨fun h => absurd h hc, ih hG' hv⟩

/-- **The declarations entry after a filter**: a filter that drops only procedures and lemmas and
    keeps a lemma by its name and metadata carries the declarations entry's specification back,
    for the assertions that are no dropped lemma (the lemma with its name and metadata is still
    there). -/
theorem entrySpecHolds_decls_filter {K : Decl → Bool}
    {keepName : String → Imperative.MetaData Expression → Bool}
    (hK : DropsOnlyProcsLemmas K) (hL : ∀ l md, K (.lemma l md) = keepName l.name md)
    {base : Lambda.Factory CoreLParams} {p : Program} {keepP keepQ : AssertId Expression → Prop}
    (hk : ∀ a, keepP a → keepQ a ∧
      ((a.label, a.md) ∈ lemmaIds p.decls → (a.label, a.md) ∈ lemmaIds (p.decls.filter K)))
    (h : EntrySpecHolds keepQ base { p with decls := p.decls.filter K } .decls) :
    EntrySpecHolds keepP base p .decls := by
  intro a ρ₀ hρ hstd ha k t ⟨cfg, hr⟩
  obtain ⟨⟨k', c'', hr'⟩, hm⟩ := declsRun_filter hK hL hr
  have hv := h a ρ₀ ⟨(runtimeFactoryOf_filter hK base p.decls).symm ▸ hρ.1, hρ.2⟩ hstd
    (hk a ha).1 k' _ ⟨c'', hr'⟩
  refine assertionsValidFromP_of_filter (G := keptEvent keepName) (fun e he hG => ?_) hv
  cases e with
  | assume c => simp [keptEvent] at hG
  | cover c => simp [keptEvent] at hG
  | assert c => simp [keptEvent] at hG
  | check c =>
    refine ⟨c, rfl, fun ⟨h1, h2⟩ => ?_⟩
    obtain ⟨l, md, hl, hn, hmd⟩ := hm c he _ _ rfl
    have hid : (a.label, a.md) ∈ lemmaIds p.decls :=
      List.mem_filterMap.2 ⟨_, hl, by simp [← h1, ← h2, hn, hmd]⟩
    obtain ⟨d, hd, hd'⟩ := List.mem_filterMap.1 ((hk a ha).2 hid)
    obtain ⟨hdm, hKd⟩ := List.mem_filter.1 hd
    rcases d with _ | _ | ⟨l', md'⟩ | _ | _ | _ | _ <;> simp only [reduceCtorEq, Option.some.injEq,
      Prod.mk.injEq] at hd'
    simp only [keptEvent, h1, h2] at hG
    rw [hL, hd'.1, hd'.2] at hKd
    exact absurd hKd (by simp [hG])

/-- When the filter keeps every procedure named `n`, procedure lookup by `n` is unchanged. -/
theorem findProcByString?_filter {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K) {n : String}
    {p : Program} (hn : ∀ d ∈ p.decls, IsProcNamed n d → K d = Bool.true) :
    ({ p with decls := p.decls.filter K } : Program).findProcByString? n = p.findProcByString? n :=
  congrArg (·.bind Decl.getProc?) (find?_filter hK hn)

/-- Dropping procedures and lemmas keeps the axioms before a procedure. -/
theorem axiomsBefore_filter {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K) {n : String}
    {p : Program} (hn : ∀ d ∈ p.decls, IsProcNamed n d → K d = Bool.true)
    (ρ : Imperative.Env Expression) :
    Core.Specification.AxiomsBeforeProcedureDecl n { p with decls := p.decls.filter K } ρ ↔
      Core.Specification.AxiomsBeforeProcedureDecl n p ρ := by
  unfold Core.Specification.AxiomsBeforeProcedureDecl
  rw [declsBeforeProcedure_filter hn]
  refine iff_of_eq (List.foldr_filter_of_drop (fun d hd y => ?_) _ _)
  rcases hK d hd with ⟨q, md, rfl⟩ | ⟨l, md, rfl⟩ <;> rfl

/-- A call-free statement list runs alike whatever the procedure lookup, so a triple over its
    block carries from one lookup to another. -/
private theorem tripleWith_lookup_callFree {π π' : String → Option Procedure}
    {I : Imperative.ConditionInterp Expression} {params : Core.Logic.InitEnvWFParams}
    {Pre Post : Imperative.Env Expression → Prop} {ss : Statements}
    (hnc : Statements.noCalls ss = Bool.true)
    (h : Strata.Logic.Hoare.TripleWith (Core.Logic.EventLang.coreBlock π') I params Pre
      [.block "" ss #[]] Post) :
    Strata.Logic.Hoare.TripleWith (Core.Logic.EventLang.coreBlock π) I params Pre
      [.block "" ss #[]] Post := by
  intro ρ₀ hpre hinit
  obtain ⟨h1, h2⟩ := h ρ₀ hpre hinit
  have hc := Core.Logic.callFree_wrap (l := "") (md := #[]) (ρ := ρ₀) hnc
  refine ⟨fun cfg tr hr => h1 cfg tr
    (Core.Logic.star_core π' (Core.Logic.star_evalE hr hc)), fun ρ' tr ht hr => ?_⟩
  refine h2 ρ' tr (ht.imp (fun h => ?_) (Exists.imp fun _ h => ?_)) hr
  all_goals exact Core.Logic.star_core π' (Core.Logic.star_evalE h hc)

/-- An instance of a procedure has a CFG body exactly when the procedure has. -/
private theorem instantiateTypes_isCfg {q qi : Procedure} {tys : List Expression.Ty}
    (h : q.instantiateTypes tys = some qi) : qi.body.isCfg = q.body.isCfg := by
  unfold Procedure.instantiateTypes at h
  split at h
  · split at h <;> cases h
    rfl
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨ms, -, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only [Procedure.mapTys]
  split <;> rename_i hb <;> rw [hb] <;> rfl

/-- **A procedure's contract after a filter, on a call-free program without CFG bodies**: when
    the filter, which drops only procedures and lemmas, keeps every procedure named `n`, the
    contract of `n` in the output gives the one in the input. -/
private theorem contractTripleOver_filter_callFree {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K)
    {base : Lambda.Factory CoreLParams} {p : Program} {params : Core.Logic.InitEnvWFParams}
    {n : String} (hn : ∀ d ∈ p.decls, IsProcNamed n d → K d = Bool.true)
    (hnc : ProgramFact.noCalls.holds p) (hcfg : ProgramFact.noCFGBodies.holds p)
    (h : contractTripleOverStd base { p with decls := p.decls.filter K } params n) :
    contractTripleOverStd base p params n := by
  obtain ⟨q, hq, hT⟩ := h
  rw [findProcByString?_filter hK hn] at hq
  refine ⟨q, hq, fun tys qi hi => ?_⟩
  obtain ⟨hty, hb⟩ := hT tys qi hi
  refine ⟨hty, ?_⟩
  obtain ⟨md, hmem⟩ : ∃ md, Decl.proc q md ∈ p.decls := by
    obtain ⟨d, hd, hg⟩ := Option.bind_eq_some_iff.1 hq
    have hdm := Program.find?_mem hd
    cases d <;> simp_all only [Decl.getProc?, reduceCtorEq, Option.some.injEq]
    exact ⟨_, hdm⟩
  rw [declsBeforeProcedure_filter hn, foldl_addToRuntimeFactory_filter hK] at hb
  revert hb
  cases hbody : qi.body with
  | structured bss opq =>
    intro hb
    have hnc' := instantiateTypes_noCalls
      (fun _ _ hb => ProgramFact.noCalls_of_program hnc hmem hb) hi hbody
    exact fun ρ₀ hpre hinit => tripleWith_lookup_callFree hnc' hb ρ₀
      ⟨hpre.1, (axiomsBefore_filter hK hn ρ₀).2 hpre.2.1, hpre.2.2⟩ hinit
  | cfg g opq =>
    have hs := List.all_eq_true.1 hcfg _ hmem
    have hc := instantiateTypes_isCfg hi
    rw [hbody] at hc
    revert hs hc
    cases hqb : q.body <;> simp [hqb, Decl.isStructuredOrNonProc, Imperative.Body.isCfg,
      Imperative.Body.getCfg, Except.isOk, Except.toBool]
  | abstract => exact fun _ => trivial

/-- Two Core identifiers with the same name are equal. -/
private theorem ident_eq_of_name {x y : Expression.Ident} (h : x.name = y.name) : x = y := by
  cases x
  cases y
  simp_all

/-- The names a procedure declaration introduces: its name. -/
private theorem procNamed_names {n : String} {d : Decl} (h : IsProcNamed n d) :
    d.kind = DeclKind.proc ∧ Decl.names d = [⟨n, ()⟩] := by
  rcases d with _ | _ | _ | _ | ⟨q, md⟩ | _ | _ <;> simp only [IsProcNamed] at h
  exact ⟨rfl, by simp [Decl.names, Decl.name, ident_eq_of_name (y := ⟨n, ()⟩) h]⟩

/-- Two procedures with the same name among declarations whose procedure names are distinct
    are the same declaration. -/
private theorem procNamed_unique {n : String} {p : Program} (hu : p.ProcNamesUnique) {d₁ d₂ : Decl}
    (h₁ : d₁ ∈ p.decls) (h₂ : d₂ ∈ p.decls) (n₁ : IsProcNamed n d₁) (n₂ : IsProcNamed n d₂) :
    d₁ = d₂ := by
  have hk : ∀ {d}, IsProcNamed n d → Decl.isProcNamed n d = Bool.true := fun {d} h => by
    rcases d with _ | _ | _ | _ | ⟨q, md⟩ | _ | _ <;> simp_all [IsProcNamed, Decl.isProcNamed]
  have m₁ := List.mem_filter.2 ⟨h₁, hk n₁⟩
  have m₂ := List.mem_filter.2 ⟨h₂, hk n₂⟩
  have hl := hu n
  generalize p.decls.filter (Decl.isProcNamed n) = L at hl m₁ m₂
  rcases L with _ | ⟨x, _ | ⟨y, L⟩⟩
  · simp at m₁
  · simp_all
  · simp at hl

/-- A procedure lookup by name finds a procedure declaration with that name. -/
theorem findProcByString?_decl {p : Program} {n : String} {q : Procedure}
    (h : p.findProcByString? n = some q) :
    ∃ md, Decl.proc q md ∈ p.decls ∧ IsProcNamed n (.proc q md) := by
  obtain ⟨d, hd, hg⟩ := Option.bind_eq_some_iff.1 h
  rcases d with _ | _ | _ | _ | ⟨q', md⟩ | _ | _ <;> simp only [Decl.getProc?, reduceCtorEq,
    Option.some.injEq] at hg
  subst hg
  refine ⟨md, Program.find?_mem hd, ?_⟩
  unfold Program.find? at hd
  generalize p.decls = ds at hd
  induction ds with
  | nil => simp [Program.find?.go] at hd
  | cons e ds ih =>
    simp only [Program.find?.go] at hd
    split at hd
    · rename_i hc
      simp only [Option.some.injEq] at hd
      subst hd
      simp only [Decl.kind, Decl.name, Bool.and_eq_true, beq_iff_eq] at hc
      simp [IsProcNamed, hc.2]
    · exact ih hd

/-- Among procedures with distinct names, a filter output that has a procedure named `n` kept
    every procedure named `n`. -/
theorem filter_keeps_named {K : Decl → Bool} {p : Program} (hnd : p.ProcNamesUnique) {n : String}
    {q' : Procedure}
    (hq : ({ p with decls := p.decls.filter K } : Program).findProcByString? n = some q') :
    ∀ d ∈ p.decls, IsProcNamed n d → K d = Bool.true := by
  obtain ⟨md, hm, hn⟩ := findProcByString?_decl hq
  obtain ⟨hmp, hK⟩ := List.mem_filter.1 hm
  exact fun d hd hdn => procNamed_unique hnd hd hmp hdn hn ▸ hK

/-- **A procedure filter carries specifications back along its route, on call-free programs
    without CFG bodies whose procedures have distinct names.** -/
theorem filter_routes_callFree {ps : List String} {k : Bool} :
    PhaseRoutesSpecsFrom (fun _ p => ProgramFact.noCalls.holds p ∧
      ProgramFact.noCFGBodies.holds p ∧ p.ProcNamesUnique) filterRoute filterKeep
      (filterProceduresPipelinePhase ps k) := by
  intro s p s' p' ⟨hnc, hcfg, hnd⟩ hrun n targets hr keep' ht
  obtain ⟨hF, -, rfl⟩ := filter_runs hrun
  cases n with
  | proc n =>
    simp only [filterRoute] at hr
    split at hr <;> cases hr
    rename_i hs
    obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.1 hs
    intro q hq params
    have hT := ht (.proc n) List.mem_cons_self q' hq' params
    rw [hF] at hT
    exact contractTripleOver_filter_callFree (filterKeepDecl_drops _ _ _ _)
      (filter_keeps_named hnd hq') hnc hcfg hT
  | decls =>
    cases hr
    exact entrySpecHolds_decls_filter (keepName := filterKeepLemma (filterCG s p) p ps k)
      (filterKeepDecl_drops _ _ _ _) (fun _ _ => rfl)
      (fun a ha => ⟨ha.2 _ List.mem_cons_self, ha.1⟩) (hF ▸ ht .decls List.mem_cons_self)

/-! ## The invariant after a filter -/

/-- The shared facts give distinct procedure names. -/
theorem Base.procNames {moreFns : Lambda.Factory CoreLParams} {s : Transform.CoreTransformState}
    {p : Program} (h : Base moreFns s p) : p.ProcNamesUnique := by
  rw [Program.procNamesUnique_iff,
    show Decl.procName? = fun d => match d with | .proc q _ => some q.header.name.name | _ => none
      from funext fun d => by cases d <;> rfl]
  exact h.procNamesNodup

/-- Among procedures with distinct names, a filter keeps every procedure named like one it
    keeps. -/
private theorem filter_kept_named {K : Decl → Bool} {p : Program} (hnd : p.ProcNamesUnique)
    {q : Procedure} {md : Imperative.MetaData Expression} (hq : Decl.proc q md ∈ p.decls.filter K) :
    ∀ d ∈ p.decls, IsProcNamed q.header.name.name d → K d = Bool.true := by
  obtain ⟨hqm, hqK⟩ := List.mem_filter.1 hq
  exact fun d hd hdn => procNamed_unique hnd hd hqm hdn rfl ▸ hqK

/-- A name no procedure of `ds` has. -/
private theorem exists_fresh_procName (ds : List Decl) :
    ∃ n, ∀ d ∈ ds, ¬ IsProcNamed n d := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ q md, Decl.proc q md ∈ ds → q.header.name.name.length < N := by
    induction ds with
    | nil => exact ⟨0, by simp⟩
    | cons d ds ih =>
      obtain ⟨N, hN⟩ := ih
      refine ⟨N + (match d with | .proc q _ => q.header.name.name.length + 1 | _ => 0),
        fun q md hm => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · simp only
        omega
      · exact Nat.lt_of_lt_of_le (hN q md hm) (Nat.le_add_right _ _)
  refine ⟨String.ofList (List.replicate N 'x'), fun d hd hn => ?_⟩
  rcases d with _ | _ | _ | _ | ⟨q, md⟩ | _ | _ <;> simp only [IsProcNamed] at hn
  have hlen := hN q md hd
  rw [hn, String.length_ofList, List.length_replicate] at hlen
  exact Nat.lt_irrefl _ hlen

/-- Dropping procedures and lemmas keeps the datatype blocks. -/
private theorem programDatatypes_filter {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K) (p : Program) :
    programDatatypes { p with decls := p.decls.filter K } = programDatatypes p := by
  unfold programDatatypes
  simp only
  induction p.decls with
  | nil => rfl
  | cons d ds ih =>
    by_cases hd : K d = Bool.true
    · simp [List.filter_cons_of_pos hd, List.filterMap_cons, ih]
    · rw [List.filter_cons_of_neg hd, ih]
      rcases hK d (by simpa using hd) with ⟨q, md, rfl⟩ | ⟨l, md, rfl⟩ <;> rfl

/-- The declarations before a procedure no declaration names are all of them. -/
private theorem declsBeforeProcedure_of_none {p : Program} {n : String}
    (h : ∀ d ∈ p.decls, ¬ IsProcNamed n d) : p.declsBeforeProcedure n = p.decls := by
  unfold Program.declsBeforeProcedure
  generalize p.decls = ds at h
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd := h d List.mem_cons_self
    rw [List.takeWhile_cons, ih fun d' hd' => h d' (List.mem_cons_of_mem _ hd')]
    rcases d with _ | _ | _ | _ | ⟨q, md⟩ | _ | _ <;> simp_all [IsProcNamed]

/-- **The declarations before a procedure of a filter output**, among procedures with distinct
    names: the filtered declarations before some procedure name of the input. -/
private theorem declsBeforeProcedure_filter_exists {K : Decl → Bool} {p : Program}
    (hnd : p.ProcNamesUnique) (n : String) :
    ∃ n', ({ p with decls := p.decls.filter K } : Program).declsBeforeProcedure n =
      (p.declsBeforeProcedure n').filter K := by
  by_cases hn : ∀ d ∈ p.decls, IsProcNamed n d → K d = Bool.true
  · exact ⟨n, declsBeforeProcedure_filter hn⟩
  · obtain ⟨n₀, hn₀⟩ := exists_fresh_procName p.decls
    have hnone : ∀ d ∈ p.decls.filter K, ¬ IsProcNamed n d := by
      intro d hd hdn
      rcases d with _ | _ | _ | _ | ⟨q, md⟩ | _ | _ <;> simp only [IsProcNamed] at hdn
      subst hdn
      exact hn (filter_kept_named hnd hd)
    exact ⟨n₀, (declsBeforeProcedure_of_none hnone).trans
      (congrArg (List.filter K) (declsBeforeProcedure_of_none hn₀).symm)⟩

/-- Dropping procedures and lemmas keeps the datatypes and functions the declarations add to a
    runtime factory. -/
private theorem declsNames_filter {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K) (ds : List Decl) :
    declsDatatypeNames (ds.filter K) = declsDatatypeNames ds ∧
      (ds.filter K).flatMap (fun d => d.funcNames.map (·.name)) =
        ds.flatMap (fun d => d.funcNames.map (·.name)) := by
  induction ds with
  | nil => exact ⟨rfl, rfl⟩
  | cons d ds ih =>
    by_cases hd : K d = Bool.true
    · simp only [List.filter_cons_of_pos hd, declsDatatypeNames, List.flatMap_cons] at ih ⊢
      exact ⟨by rw [ih.1], by rw [ih.2]⟩
    · rcases hK d (by simpa using hd) with ⟨q, md, rfl⟩ | ⟨l, md, rfl⟩ <;>
      · simp only [List.filter_cons_of_neg hd, declsDatatypeNames, List.flatMap_cons] at ih ⊢
        exact ⟨by rw [ih.1]; rfl, by rw [ih.2]; simp [Decl.funcNames]⟩

/-- **Dropping procedures and lemmas keeps that standard models of the declarations before any
    procedure expand to one of all of them** (`ProcModelsExpand`): a procedure of the filtered
    declarations is a procedure of the input, the filtered prefix before it and its suffix are a
    prefix of the input before it and its suffix, filtered, and dropping procedures and lemmas
    keeps the runtime factory and the names the declarations add to it. -/
theorem ProcModelsExpand.filter {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K)
    {base : Lambda.Factory CoreLParams} {p : Program} (h : ProcModelsExpand base p) :
    ProcModelsExpand base { p with decls := p.decls.filter K } := by
  intro i qp md hi M hM hS hC hR ⟨σ, hA⟩
  obtain ⟨j, hj, ht, hd⟩ := List.filter_getElem?_take_drop (K := K) hi
  obtain ⟨M', hM', hS', hC', hR', hE⟩ :=
    h j qp md hj M (by rw [hM]; dsimp only; rw [ht, runtimeFactoryOf_filter hK]) hS hC hR
      ⟨σ, fun a md' ha => hA a md' (by
        rw [ht]
        refine List.mem_filter.2 ⟨ha, ?_⟩
        cases hk : K (.ax a md') with
        | true => rfl
        | false => rcases hK _ hk with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h)⟩
  refine ⟨M', by rw [hM']; dsimp only; rw [runtimeFactoryOf_filter hK], hS', hC', hR', ?_⟩
  unfold Program.funcNames at hE ⊢
  dsimp only at hE ⊢
  rw [hd, (declsNames_filter hK _).1, (declsNames_filter hK _).2]
  exact hE

/-- The internal names of a filtered program are among those of the program, which
    `Program.internalNames` collects declaration by declaration. -/
private theorem internalNames_filter (K : Decl → Bool) {p : Program} (x : String)
    (hx : x ∈ ({ p with decls := p.decls.filter K } : Program).internalNames) :
    x ∈ p.internalNames := by
  obtain ⟨hi, d, hd, hx⟩ := (Program.mem_internalNames _ x).1 hx
  exact (Program.mem_internalNames p x).2 ⟨hi, d, (List.mem_filter.1 hd).1, hx⟩

/-- **Dropping declarations keeps the record of the claimed prefixes covering the internal
    names**: the filtered program keeps the record, and its internal names are among those of
    the input, which `Program.internalNames` collects declaration by declaration. -/
theorem identPrefixesCovered_filter (K : Decl → Bool) {p : Program}
    (h : p.identPrefixesCovered = Bool.true) :
    ({ p with decls := p.decls.filter K } : Program).identPrefixesCovered = Bool.true :=
  Program.identPrefixesCovered_of_sub (p := p) rfl (internalNames_filter K) h

/-- **The shared facts after a filter**: a filter that drops only procedures and lemmas, ending
    in a state with the same factory, name generator and trust in the recorded prefixes, keeps
    `Base`. -/
theorem Base.filterT {moreFns : Lambda.Factory CoreLParams}
    {s s' : Transform.CoreTransformState} {p : Program} {K : Decl → Bool}
    (hK : DropsOnlyProcsLemmas K) (hF : s'.factory = s.factory) (hG : s'.genState = s.genState)
    (hT : s'.identPrefixesTrusted = s.identPrefixesTrusted) (h : Base moreFns s p) :
    Base moreFns s' { p with decls := p.decls.filter K } := by
  have hnd := h.procNames
  have hmem : ∀ {d}, d ∈ p.decls.filter K → d ∈ p.decls := fun hd => (List.mem_filter.1 hd).1
  have hsub : (lemmaLabels (p.decls.filter K)).Sublist (lemmaLabels p.decls) :=
    (List.filter_sublist.filterMap _).map _
  refine
    { declsTyped := fun d hd => h.declsTyped d (hmem hd)
      contractsTyped := fun q md hq => h.contractsTyped q md (hmem hq)
      funcsTyped := fun d hd => h.funcsTyped d (hmem hd)
      lemmaNamesNodup := h.lemmaNamesNodup.sublist hsub
      lemmaNamesNotProcs := fun n hn q md hq => h.lemmaNamesNotProcs n (hsub.subset hn) q md
        (hmem hq)
      funcOpsDeclared := fun i d hd => ?_
      funcPrecondsScoped := fun d hd => h.funcPrecondsScoped d (hmem hd)
      stateFuncPrecondsScoped := hF ▸ h.stateFuncPrecondsScoped
      stateFvarsAnnotatedOnce := hF ▸ h.stateFvarsAnnotatedOnce
      stateConstrsShaped := hF ▸ h.stateConstrsShaped
      funcNamesFresh := fun fac hfac d hd => h.funcNamesFresh fac
        (by rwa [wpFactory, programDatatypes_filter hK] at hfac) d (hmem hd)
      framesOK := fun q md hq => h.framesOK q md (hmem hq)
      factorySound := hF ▸ h.factorySound
      postScoped := fun q md hq => h.postScoped q md (hmem hq)
      distinctsTyped := fun n es md hd => h.distinctsTyped n es md (hmem hd)
      constrSortsKept := fun n => ?_
      callerTrusted := h.callerTrusted
      funcNamesNotInState := fun d hd => hF ▸ h.funcNamesNotInState d (hmem hd)
      funcNamesNotDatatype := fun d hd f hf g hg => h.funcNamesNotDatatype d (hmem hd) f hf g
        ((List.Sublist.flatMap_of_sublist _ List.filter_sublist).subset hg)
      stateOpsClosed := hF ▸ h.stateOpsClosed
      procNamesNodup := h.procNamesNodup.sublist (List.filter_sublist.filterMap _)
      oldNamesFresh := fun q md hq => h.oldNamesFresh q md (hmem hq)
      genWF := hG ▸ h.genWF
      contractsDeclTyped := fun q md hq => h.contractsDeclTyped q md (hmem hq)
      stateFuncPrecondsTyped := hF ▸ h.stateFuncPrecondsTyped
      funcPrecondsAnnotated := fun d hd => h.funcPrecondsAnnotated d (hmem hd)
      bodiesDefUse := fun q md hq => ?_
      axiomsTyVarFree := fun n d hd => ?_
      blockTypeArgsNodup := fun b md hb => h.blockTypeArgsNodup b md (hmem hb)
      datatypesApartKnown := fun b md hb => h.datatypesApartKnown b md (hmem hb)
      funcNamesNodup :=
        h.funcNamesNodup.sublist ((List.Sublist.flatMap_of_sublist _ List.filter_sublist).map _)
      prefixesCovered := fun ht =>
        identPrefixesCovered_filter K (h.prefixesCovered (hT.symm.trans ht))
      prefixesRecorded :=
        Program.prefixesRecorded_of_sub (p := p) rfl (internalNames_filter K) h.prefixesRecorded
      funcFormalsNodup := fun d hd => h.funcFormalsNodup d (hmem hd)
      stateFnsLocal := h.stateFnsLocal.of_factory_eq hF
      lemmaOpsAnnotated := fun l md hl => by
        rw [hF, runtimeFactoryOf_filter hK]
        exact h.lemmaOpsAnnotated l md (hmem hl)
      funcsFvarsOnce := fun d hd => h.funcsFvarsOnce d (hmem hd)
      blockFieldsScoped := fun b md hb => h.blockFieldsScoped b md (hmem hb) }
  · obtain ⟨j, hj, ht⟩ := List.filter_getElem?_take hd
    intro f hf e he o ho
    rw [hF, ht, runtimeFactoryOf_filter hK]
    exact h.funcOpsDeclared j d hj f hf e he o ho
  · obtain ⟨n', e⟩ := declsBeforeProcedure_filter_exists (K := K) hnd n
    rw [hF, e, runtimeFactoryOf_filter hK]
    exact h.constrSortsKept n'
  · rw [hF, declsBeforeProcedure_filter (filter_kept_named hnd hq), runtimeFactoryOf_filter hK]
    exact h.bodiesDefUse q md (hmem hq)
  · obtain ⟨n', e⟩ := declsBeforeProcedure_filter_exists (K := K) hnd n
    rw [e] at hd
    exact h.axiomsTyVarFree n' d (List.mem_filter.1 hd).1

/-- **The shared facts after a filter, with expanding models**: such a filter keeps
    `BaseModels`, since dropping procedures and lemmas keeps the expansion of standard models
    (`ProcModelsExpand.filter`). -/
theorem BaseModels.filterT {moreFns : Lambda.Factory CoreLParams}
    {s s' : Transform.CoreTransformState} {p : Program} {K : Decl → Bool}
    (hK : DropsOnlyProcsLemmas K) (hF : s'.factory = s.factory) (hG : s'.genState = s.genState)
    (hT : s'.identPrefixesTrusted = s.identPrefixesTrusted) (h : BaseModels moreFns s p) :
    BaseModels moreFns s' { p with decls := p.decls.filter K } :=
  { h.toBase.filterT hK hF hG hT with modelsExpand := hF ▸ h.modelsExpand.filter hK }

/-- Dropping declarations keeps the typing of the monomorphic procedures. -/
theorem MonoBodiesTyped.filter {p : Program} {K : Decl → Bool} (h : MonoBodiesTyped p) :
    MonoBodiesTyped { p with decls := p.decls.filter K } :=
  fun q md body opq hq => h q md body opq (List.mem_filter.1 hq).1

/-- Dropping declarations keeps the typing of the polymorphic procedures at ground instances. -/
theorem PolyBodiesTyped.filter {p : Program} {K : Decl → Bool} (h : PolyBodiesTyped p) :
    PolyBodiesTyped { p with decls := p.decls.filter K } :=
  fun q md hq => h q md (List.mem_filter.1 hq).1

/-- A Boolean check of every declaration survives dropping some. -/
private theorem all_filter_of_all {l : List Decl} {K f : Decl → Bool} (h : l.all f = Bool.true) :
    (l.filter K).all f = Bool.true :=
  List.all_eq_true.2 fun d hd => List.all_eq_true.1 h d (List.mem_filter.1 hd).1

/-- Dropping procedures and lemmas keeps the scoping and annotation of expressions. -/
theorem ScopedAnnotated.filter {s s' : Transform.CoreTransformState} {p : Program}
    {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K) (hnd : p.ProcNamesUnique)
    (hF : s'.factory = s.factory) (h : ScopedAnnotated s p) :
    ScopedAnnotated s' { p with decls := p.decls.filter K } := by
  refine ⟨?_, fun q md ss opq hq hb => ?_⟩
  · have ha := h.1
    simp only [ProgramFact.holds, Program.allExprs, List.all_filter] at ha ⊢
    exact List.all_eq_true.2 fun d hd => by simp [List.all_eq_true.1 ha d hd]
  · rw [hF, declsBeforeProcedure_filter (filter_kept_named hnd hq), runtimeFactoryOf_filter hK]
    exact h.2 q md ss opq (List.mem_filter.1 hq).1 hb

/-- Dropping declarations keeps the operators annotated at instances of their signatures. -/
theorem OpsAnnotated.filter {s s' : Transform.CoreTransformState} {p : Program}
    {K : Decl → Bool} (hF : s'.factory = s.factory) (h : OpsAnnotated s p) :
    OpsAnnotated s' { p with decls := p.decls.filter K } :=
  ⟨fun d hd => hF ▸ h.1 d (List.mem_filter.1 hd).1,
    fun q md ss opq hq => hF ▸ h.2 q md ss opq (List.mem_filter.1 hq).1⟩

/-- Dropping procedures and lemmas keeps what precondition elimination reads. -/
theorem CallFreeReady.filter {s s' : Transform.CoreTransformState} {p : Program}
    {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K) (hnd : p.ProcNamesUnique)
    (hF : s'.factory = s.factory) (h : CallFreeReady s p) :
    CallFreeReady s' { p with decls := p.decls.filter K } := by
  have hmem : ∀ {d}, d ∈ p.decls.filter K → d ∈ p.decls := fun hd => (List.mem_filter.1 hd).1
  refine
    { contractOpsScoped := fun q md hq => ?_
      exprsAnnotB := fun d hd => h.exprsAnnotB d (hmem hd)
      exprsOpsConsistent := fun d hd => ?_
      funcOpsConsistent := fun k => ?_
      runtimeFactoryWF := fun k => ?_
      datatypesAdd := fun b md hb => h.datatypesAdd b md (hmem hb)
      monoBodiesParamTyped := fun q md body opq hq => h.monoBodiesParamTyped q md body opq (hmem hq)
      bodyHeadsTyped := fun q md hq => h.bodyHeadsTyped q md (hmem hq) }
  · rw [hF, declsBeforeProcedure_filter (filter_kept_named hnd hq), runtimeFactoryOf_filter hK]
    exact h.contractOpsScoped q md (hmem hq)
  · rw [hF, runtimeFactoryOf_filter hK]
    exact h.exprsOpsConsistent d (hmem hd)
  · obtain ⟨j, e⟩ := List.filter_take_exists (K := K) p.decls k
    rw [hF, e, runtimeFactoryOf_filter hK]
    exact h.funcOpsConsistent j
  · obtain ⟨j, e⟩ := List.filter_take_exists (K := K) p.decls k
    rw [hF, e, runtimeFactoryOf_filter hK]
    exact h.runtimeFactoryWF j

/-- Dropping procedures and lemmas keeps Simplify's factory of the program. -/
private theorem programFactory_filter {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K) (p : Program) :
    Core.Simplify.programFactory { p with decls := p.decls.filter K } =
      Core.Simplify.programFactory p := by
  unfold Core.Simplify.programFactory
  dsimp only
  congr 1
  funext F
  rw [List.forIn_filter_of_drop, List.flatMap_filter_of_drop]
  · intro d hd
    rcases hK d hd with ⟨q, md, rfl⟩ | ⟨l, md, rfl⟩ <;> rfl
  · intro d hd F
    rcases hK d hd with ⟨q, md, rfl⟩ | ⟨l, md, rfl⟩ <;> rfl

/-- Dropping procedures and lemmas keeps what `genOpaqueTypeParams` reads. -/
theorem PolyReady.filter {s s' : Transform.CoreTransformState} {p : Program}
    {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K) (hF : s'.factory = s.factory)
    (h : PolyReady s p) : PolyReady s' { p with decls := p.decls.filter K } := by
  have hmem : ∀ {d}, d ∈ p.decls.filter K → d ∈ p.decls := fun hd => (List.mem_filter.1 hd).1
  refine ⟨⟨fun q md hq => h.typeSpec.typed q md (hmem hq),
    fun q md hq => h.typeSpec.declTys q md (hmem hq),
    fun q md hq => h.typeSpec.mono q md (hmem hq)⟩, fun t ht F t₁ hr => ?_⟩
  rw [programFactory_filter hK] at hr
  obtain ⟨h1, h2, h3⟩ := h.simplifyReady t (ht.trans hF) F t₁ hr
  exact ⟨h1, fun q md ss opq hq => h2 q md ss opq (hmem hq),
    fun q md hq => h3 q md (hmem hq)⟩

/-- Dropping procedures and lemmas keeps the program functions well formed. -/
theorem ProgramFuncsWF.filter {s s' : Transform.CoreTransformState} {p : Program}
    {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K) (hF : s'.factory = s.factory)
    (h : ProgramFuncsWF s p) : ProgramFuncsWF s' { p with decls := p.decls.filter K } := by
  intro d hd f hf
  rw [hF, runtimeFactoryOf_filter hK]
  exact h d (List.mem_filter.1 hd).1 f hf

/-! ## The carried facts of type checking after a filter -/

/-- A fold over the indexed declarations relates its results over the kept declarations and
    over all of them, at any starting indices, when its step relates results whatever the
    indices and passes over the dropped declarations. -/
private theorem foldl_zipIdx_filter_rel {σ : Type} {K : Decl → Bool} (R : σ → σ → Prop)
    (st : σ → Decl × Nat → σ) (hst : ∀ a b d i j, R a b → R (st a (d, i)) (st b (d, j)))
    (hid : ∀ a d i, K d = Bool.false → st a (d, i) = a) :
    ∀ (ds : List Decl) (k k' : Nat) (a b : σ), R a b →
      R (((ds.filter K).zipIdx k).foldl st a) ((ds.zipIdx k').foldl st b)
  | [], _, _, _, _, h => h
  | d :: ds, k, k', a, b, h => by
    by_cases hd : K d = Bool.true
    · simp only [List.filter_cons_of_pos hd, List.zipIdx_cons, List.foldl_cons]
      exact foldl_zipIdx_filter_rel R st hst hid ds _ _ _ _ (hst a b d k k' h)
    · simp only [List.filter_cons_of_neg hd, List.zipIdx_cons, List.foldl_cons,
        hid b d k' (by simpa using hd)]
      exact foldl_zipIdx_filter_rel R st hst hid ds k _ a b h

/-- Two accumulators of the polymorphic-function index with the same functions by name and the
    same indexed names keep both after adding a function at any indices. -/
private theorem insertIfPoly_rel {a b : Std.HashMap String Function × Std.HashMap String Nat}
    (h : a.1 = b.1 ∧ ∀ n, (a.2.get? n).isSome = (b.2.get? n).isSome) (i j : Nat) (f : Function) :
    (MonomorphizeFunctions.collectPolymorphicFuncDecls.insertIfPoly a i f).1 =
        (MonomorphizeFunctions.collectPolymorphicFuncDecls.insertIfPoly b j f).1 ∧
      ∀ n, ((MonomorphizeFunctions.collectPolymorphicFuncDecls.insertIfPoly a i f).2.get?
          n).isSome =
        ((MonomorphizeFunctions.collectPolymorphicFuncDecls.insertIfPoly b j f).2.get?
          n).isSome := by
  unfold MonomorphizeFunctions.collectPolymorphicFuncDecls.insertIfPoly
  split
  · exact h
  · refine ⟨by rw [h.1], fun n => ?_⟩
    have h2 := h.2 n
    simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at h2 ⊢
    split
    · rfl
    · exact h2

/-- **Dropping procedures and lemmas keeps the polymorphic-function index of monomorphization**
    but for its declaration indices: the same functions by name, and the same names indexed. -/
private theorem polyIndex_filter {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K) (p : Program)
    (F : Lambda.Factory CoreLParams) :
    (MonomorphizeFunctions.collectPolymorphicFuncDecls
        { p with decls := p.decls.filter K } F).functionByName =
      (MonomorphizeFunctions.collectPolymorphicFuncDecls p F).functionByName ∧
    ∀ n, ((MonomorphizeFunctions.collectPolymorphicFuncDecls
        { p with decls := p.decls.filter K } F).declIdxByName.get? n).isSome =
      ((MonomorphizeFunctions.collectPolymorphicFuncDecls p F).declIdxByName.get? n).isSome := by
  unfold MonomorphizeFunctions.collectPolymorphicFuncDecls
  dsimp only
  refine foldl_zipIdx_filter_rel (K := K)
    (fun a b : Std.HashMap String Function × Std.HashMap String Nat =>
      a.1 = b.1 ∧ ∀ n, (a.2.get? n).isSome = (b.2.get? n).isSome) _ ?_ ?_ p.decls 0 0 _ _
    ⟨rfl, fun _ => rfl⟩
  · intro a b d i j hr
    cases d with
    | recFuncBlock fs _ =>
      induction fs generalizing a b with
      | nil => exact hr
      | cons f fs ih => exact ih _ _ (insertIfPoly_rel hr _ _ _)
    | func f _ => exact insertIfPoly_rel hr _ _ _
    | _ => exact hr
  · intro a d i hd
    rcases hK d hd with ⟨q, md, rfl⟩ | ⟨l, md, rfl⟩ <;> rfl

/-- **Dropping procedures and lemmas keeps the polymorphic functions monomorphization indexes by
    name**: a function the index of the kept declarations finds, the index of all of them finds
    too. -/
private theorem polyLookup_filter {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K) {p : Program}
    {F : Lambda.Factory CoreLParams} {n : String} {fdef : Function}
    {src : MonomorphizeFunctions.FuncSource}
    (h : (MonomorphizeFunctions.collectPolymorphicFuncDecls
      { p with decls := p.decls.filter K } F).lookup F n = some (fdef, src)) :
    ∃ src', (MonomorphizeFunctions.collectPolymorphicFuncDecls p F).lookup F n =
      some (fdef, src') := by
  obtain ⟨h1, h2⟩ := polyIndex_filter hK p F
  have hpf : (MonomorphizeFunctions.collectPolymorphicFuncDecls
      { p with decls := p.decls.filter K } F).polyFactoryNames =
      (MonomorphizeFunctions.collectPolymorphicFuncDecls p F).polyFactoryNames := rfl
  unfold MonomorphizeFunctions.PolymorphicFuncDecls.lookup at h ⊢
  rw [h1, hpf] at h
  split at h
  · obtain ⟨i, hi, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    have hs := (h2 n).symm.trans (congrArg Option.isSome hi)
    obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.1 (hs.trans Option.isSome_some)
    exact ⟨_, by rw [hi']; rfl⟩
  · exact ⟨src, h⟩

/-- Dropping procedures and lemmas keeps the datatype blocks of the declarations. -/
private theorem dataBlocks_filter {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K) (ds : List Decl) :
    TermCheckFacts.dataBlocks (ds.filter K) = TermCheckFacts.dataBlocks ds := by
  unfold TermCheckFacts.dataBlocks
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    by_cases hd : K d = Bool.true
    · simp [List.filter_cons_of_pos hd, List.filterMap_cons, ih]
    · rw [List.filter_cons_of_neg hd, ih]
      rcases hK d (by simpa using hd) with ⟨q, md, rfl⟩ | ⟨l, md, rfl⟩ <;> rfl


/-- Dropping declarations keeps that no constant of the program holds a datatype value. -/
theorem ProgramConstsNoData.filter {p : Program} {K : Decl → Bool} (h : ProgramConstsNoData p) :
    ProgramConstsNoData { p with decls := p.decls.filter K } :=
  ⟨fun d hd => h.1 d (List.mem_filter.1 hd).1,
    fun q md ss opq hq => h.2 q md ss opq (List.mem_filter.1 hq).1⟩

/-- Dropping procedures and lemmas keeps the facts `simplify` and `nondetElim` read. -/
theorem CheckedToSpecialized.filter {s s' : Transform.CoreTransformState} {p : Program}
    {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K) (hnd : p.ProcNamesUnique)
    (hF : s'.factory = s.factory) (h : CheckedToSpecialized s p) :
    CheckedToSpecialized s' { p with decls := p.decls.filter K } where
  contractOpsBefore q md hq := by
    rw [hF, declsBeforeProcedure_filter (filter_kept_named hnd hq), runtimeFactoryOf_filter hK]
    exact h.contractOpsBefore q md (List.mem_filter.1 hq).1
  contractOpsAnnotated q md hq := by
    rw [hF, runtimeFactoryOf_filter hK]
    exact h.contractOpsAnnotated q md (List.mem_filter.1 hq).1

  constsNoData := h.constsNoData.filter
  stateKeepsCtors n g hg := h.stateKeepsCtors n g (hF ▸ hg)
  measureOpsDeclared i d hi f hf m hm o ho := by
    obtain ⟨j, hj, ht⟩ := List.filter_getElem?_take hi
    show ((runtimeFactoryOf s'.factory ((p.decls.filter K).take (i + 1)))[o.name]?).isSome
    rw [ht, hF, runtimeFactoryOf_filter hK]
    exact h.measureOpsDeclared j d hj f hf m hm o ho

/-- Dropping procedures and lemmas keeps the facts `monomorphizeFunctions` reads. -/
theorem CheckedToMonomorphic.filter {s s' : Transform.CoreTransformState} {p : Program}
    {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K) (hnd : p.ProcNamesUnique)
    (hF : s'.factory = s.factory) (h : CheckedToMonomorphic s p) :
    CheckedToMonomorphic s' { p with decls := p.decls.filter K } where
  toCheckedToSpecialized := h.toCheckedToSpecialized.filter hK hnd hF
  sigsClosed d hd := h.sigsClosed d (List.mem_filter.1 hd).1
  funcsNotSelfNamed f md hf := h.funcsNotSelfNamed f md (List.mem_filter.1 hf).1
  instancesStable d hd := h.instancesStable d (List.mem_filter.1 hd).1
  opsInstantiable d hd e he x hx fdef src hl := by
    rw [hF] at hl
    obtain ⟨src', hl'⟩ := polyLookup_filter hK hl
    exact h.opsInstantiable d (List.mem_filter.1 hd).1 e he x hx fdef src' hl'
  dtFnsApart := DatatypeFnsApart.of_sublist h.dtFnsApart
    (List.Sublist.flatMap_of_sublist _ List.filter_sublist) fun _ hn => hF ▸ hn

/-- Dropping procedures and lemmas keeps the facts `genOpaqueTypeParams` reads. -/
theorem CheckedToLoopFree.filter {s s' : Transform.CoreTransformState} {p : Program}
    {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K) (hnd : p.ProcNamesUnique)
    (hF : s'.factory = s.factory) (h : CheckedToLoopFree s p) :
    CheckedToLoopFree s' { p with decls := p.decls.filter K } where
  toCheckedToMonomorphic := h.toCheckedToMonomorphic.filter hK hnd hF
  precondsTypeCheck q md hq := h.precondsTypeCheck q md (List.mem_filter.1 hq).1
  groundInstancesScoped q md hq := h.groundInstancesScoped q md (List.mem_filter.1 hq).1
  typeNamesNotOpaque n hn := h.typeNamesNotOpaque n <| by
    unfold TypeSpec.programNamesOfKind at hn ⊢
    exact (List.Sublist.flatMap_of_sublist _ (List.filter_sublist.filter _)).subset hn

/-- Dropping procedures and lemmas keeps the facts the second filter,
    `insertLoopInvariantAsserts` and `loopElim` read. -/
theorem CheckedToTotalized.filter {s s' : Transform.CoreTransformState} {p : Program}
    {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K) (hF : s'.factory = s.factory)
    (h : CheckedToTotalized s p) :
    CheckedToTotalized s' { p with decls := p.decls.filter K } where
  toCheckedToLoopFree := h.toCheckedToLoopFree.filter hK h.procNamesUnique hF
  procNamesUnique n := Nat.le_trans (List.filter_sublist.filter _).length_le (h.procNamesUnique n)
  measuresTyped q md hq := h.measuresTyped q md (List.mem_filter.1 hq).1
  polyBodiesIntKnown q md hq := h.polyBodiesIntKnown q md (List.mem_filter.1 hq).1
  loopReadsKept q md hq := h.loopReadsKept q md (List.mem_filter.1 hq).1
  loopCondsTyped t ht F t₁ hr q md hq := by
    rw [programFactory_filter hK] at hr
    exact h.loopCondsTyped t (ht.trans hF) F t₁ hr q md (List.mem_filter.1 hq).1

/-- Dropping procedures and lemmas keeps the operators of every axiom, lemma and `distinct`
    declaration declared before it. -/
theorem PropOpsDeclared.filter {s s' : Transform.CoreTransformState} {p : Program}
    {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K) (hF : s'.factory = s.factory)
    (h : PropOpsDeclared s p) : PropOpsDeclared s' { p with decls := p.decls.filter K } :=
  fun i d hi hk e he o ho => by
    obtain ⟨j, hj, ht, -⟩ := List.filter_getElem?_take_drop hi
    show ((runtimeFactoryOf s'.factory ((p.decls.filter K).take i))[o.name]?).isSome
    rw [ht, hF, runtimeFactoryOf_filter hK]
    exact h j d hj hk e he o ho

/-- Dropping procedures and lemmas keeps the facts `termCheck` and `precondElim` read. -/
theorem CheckedToCallFree.filter {s s' : Transform.CoreTransformState} {p : Program}
    {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K) (hF : s'.factory = s.factory)
    (h : CheckedToCallFree s p) :
    CheckedToCallFree s' { p with decls := p.decls.filter K } where
  toCheckedToTotalized := h.toCheckedToTotalized.filter hK hF
  bodiesDefUse q md hq := h.bodiesDefUse q md (List.mem_filter.1 hq).1
  preScoped q md hq := h.preScoped q md (List.mem_filter.1 hq).1
  funcBodiesScoped d hd := h.funcBodiesScoped d (List.mem_filter.1 hd).1
  paramsGround q md hq := h.paramsGround q md (List.mem_filter.1 hq).1
  datatypeNamesNodup := by
    show (TermCheckFacts.blockNames (TermCheckFacts.dataBlocks (p.decls.filter K))).Nodup
    rw [dataBlocks_filter hK]
    exact h.datatypeNamesNodup
  dataParamsWF b hb := h.dataParamsWF b (by rwa [← dataBlocks_filter hK])
  rankFnsWF g hg := h.rankFnsWF g (by rwa [← dataBlocks_filter hK])
  propOpsDeclared := h.propOpsDeclared.filter hK hF
  funcMeasuresTyped d hd := h.funcMeasuresTyped d (List.mem_filter.1 hd).1
  funcParamArity d hd f hf x n targs hx blk hb :=
    h.funcParamArity d (List.mem_filter.1 hd).1 f hf x n targs hx blk
      (by rwa [← dataBlocks_filter hK])
  dtOpsResolved blk hb dt hdt c hc := by
    have hb' : blk ∈ TermCheckFacts.dataBlocks p.decls := by rwa [← dataBlocks_filter hK]
    show s'.factory[c.name.name]? = none ∧ s'.factory[c.testerName]? = none ∧
      (runtimeFactoryOf s'.factory (p.decls.filter K))[c.name.name]? = _ ∧
      (runtimeFactoryOf s'.factory (p.decls.filter K))[c.testerName]? = _
    rw [hF, runtimeFactoryOf_filter hK]
    exact h.dtOpsResolved blk hb' dt hdt c hc
  polyAnnotsRegistered i q md hi hta := by
    obtain ⟨j, hj, ht, -⟩ := List.filter_getElem?_take_drop hi
    have hP := h.polyAnnotsRegistered j q md hj hta
    rwa [← runtimeFactoryOf_filter hK, ← ht, ← hF] at hP
  statePrecondsNoData := h.statePrecondsNoData.of_factory_eq hF
  abstractContractsAnnots q md hq := h.abstractContractsAnnots q md (List.mem_filter.1 hq).1

/-- Dropping procedures and lemmas keeps that no marked well-formedness procedure calls. -/
theorem MarkedProcsCallFree.filter {p : Program} {K : Decl → Bool} (h : MarkedProcsCallFree p) :
    MarkedProcsCallFree { p with decls := p.decls.filter K } :=
  fun q md hq => h q md (List.mem_filter.1 hq).1

/-! ## The filters keep the program well typed over the state -/

/-- A filter output declares, of each kind, a sublist of the names its input declares. -/
private theorem programNamesOfKind_filter_sublist (K : Decl → Bool) (p : Program) (k : DeclKind) :
    (TypeSpec.programNamesOfKind { p with decls := p.decls.filter K } k).Sublist
      (TypeSpec.programNamesOfKind p k) := by
  unfold TypeSpec.programNamesOfKind
  exact List.Sublist.flatMap_of_sublist _ (List.filter_sublist.filter _)

/-- **Dropping procedures and lemmas keeps a program well typed** when every kept procedure finds
    each procedure it calls in the output as in the input. -/
theorem programWellTyped_filter {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K)
    {C : Lambda.LContext CoreLParams} {ts : TypeSpec.TypeScopes} {p : Program}
    (hcalls : ∀ q md, Decl.proc q md ∈ p.decls → K (.proc q md) = Bool.true →
      ProcedureCallsRel ProcSigInstOf p { p with decls := p.decls.filter K }
        q.calledProcedureNames)
    (h : TypeSpec.ProgramWellTyped C ts p) :
    TypeSpec.ProgramWellTyped C ts { p with decls := p.decls.filter K } := by
  obtain ⟨hnd, C', hds⟩ := h
  refine ⟨fun k => (programNamesOfKind_filter_sublist K p k).nodup (hnd k), C', ?_⟩
  have hty := (programNamesOfKind_filter_sublist K p .type).subset
  suffices ∀ C ts ds C'', ds ⊆ p.decls → TypeSpec.DeclsWellTyped p C ts ds C'' →
      TypeSpec.DeclsWellTyped { p with decls := p.decls.filter K } C ts (ds.filter K) C'' from
    this _ _ _ _ (List.Subset.refl _) hds
  intro C ts ds C'' hsub hd
  induction hd with
  | nil => exact .nil _ _
  | cons C₁ C₂ C₃ ts d ds hd1 _ ih =>
    have ih := ih fun x hx => hsub (List.mem_cons_of_mem _ hx)
    by_cases hk : K d = Bool.true
    · rw [List.filter_cons_of_pos hk]
      refine .cons _ _ _ _ _ _ ?_ ih
      cases hd1 with
      | proc _ _ _ hq =>
        exact .proc _ _ _ _ (hq.program_congr_calls hty (hcalls _ _ (hsub List.mem_cons_self) hk))
      | _ => constructor <;> assumption
    · rw [List.filter_cons_of_neg hk]
      rcases hK d (by simpa using hk) with ⟨q, md, rfl⟩ | ⟨l, md, rfl⟩ <;> cases hd1 <;> exact ih

/-- **Dropping procedures and lemmas keeps the program well typed over the state** when every
    kept procedure finds each procedure it calls in the output as in the input. -/
theorem TypedOverState.filter {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K)
    {s s' : Transform.CoreTransformState} {p : Program} (hF : s'.factory = s.factory)
    (hcalls : ∀ q md, Decl.proc q md ∈ p.decls → K (.proc q md) = Bool.true →
      ProcedureCallsRel ProcSigInstOf p { p with decls := p.decls.filter K }
        q.calledProcedureNames)
    (h : TypedOverState s p) : TypedOverState s' { p with decls := p.decls.filter K } := by
  obtain ⟨⟨C, hC, hO, hD, hW⟩, hWF⟩ := h
  rw [TypedOverState, hF]
  exact ⟨⟨C, hC, hO, hD, programWellTyped_filter hK hcalls hW⟩, hWF⟩

/-- A statement list without calls calls no procedure. -/
private theorem calledNames_of_noCalls : ∀ ss : Statements, Statements.noCalls ss = Bool.true →
    Statements.calledProcedureNames ss = []
  | [], _ => Statements.calledProcedureNames_nil
  | .cmd (.cmd _) :: ss, h => by
    simpa using calledNames_of_noCalls ss (noCalls_cons h).2
  | .cmd (.call ..) :: _, h => by
    simp [noCalls_eq_cons, Statement.noCalls, Stmt.allSubstmts, Statement.isNotCall] at h
  | .block _ b _ :: ss, h => by
    have ⟨h₁, h₂⟩ := noCalls_cons h
    simp [calledNames_of_noCalls b (noCalls_block h₁), calledNames_of_noCalls ss h₂]
  | .ite _ t e _ :: ss, h => by
    have ⟨h₁, h₂⟩ := noCalls_cons h
    simp [calledNames_of_noCalls t (noCalls_ite h₁).1, calledNames_of_noCalls e (noCalls_ite h₁).2,
      calledNames_of_noCalls ss h₂]
  | .loop _ _ _ b _ :: ss, h => by
    have ⟨h₁, h₂⟩ := noCalls_cons h
    simp [calledNames_of_noCalls b (noCalls_loop h₁), calledNames_of_noCalls ss h₂]
  | .exit _ _ :: ss, h => by
    simpa using calledNames_of_noCalls ss (noCalls_cons h).2

/-- A procedure of a program without calls or control-flow graph bodies calls no procedure. -/
theorem calledProcedureNames_of_noCalls {p : Program} {q : Procedure}
    {md : Imperative.MetaData Expression} (hcfg : ProgramFact.noCFGBodies.holds p)
    (hnc : ProgramFact.noCalls.holds p) (hq : Decl.proc q md ∈ p.decls) :
    q.calledProcedureNames = [] := by
  simp only [Procedure.calledProcedureNames]
  rcases hb : q.body with ⟨ss, o⟩ | ⟨g, o⟩ | _
  · exact calledNames_of_noCalls ss (ProgramFact.noCalls_of_program hnc hq hb)
  · simp only [ProgramFact.holds, Program.allStructured, List.all_eq_true] at hcfg
    have := hcfg _ hq
    simp [Decl.isStructuredOrNonProc, hb, Imperative.Body.isCfg, Except.isOk, Except.toBool] at this
  · rfl

/-- **The invariant of the typed segment after a filter, but for the call-graph cache**, which
    the filter sets. -/
theorem filter_post_typed {moreFns : Lambda.Factory CoreLParams}
    {ps : List String} {k : Bool}
    {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : Inv moreFns .typed s p) (hrun : (filterProceduresPipelinePhase ps k).Runs s p s' p') :
    Base moreFns s' p' ∧
      (StartFactoryKept moreFns Bool.false Bool.false s' ∧
        StartFactoryBounded moreFns Bool.false Bool.false s') ∧
      MonoBodiesTyped p' ∧ ProgramFuncsWF s' p' ∧
      PolyBodiesTyped p' ∧ CallFreeReady s' p' ∧ PolyReady s' p' ∧
      ScopedAnnotated s' p' ∧ OpsAnnotated s' p' := by
  have hT := filter_runs_trusted hrun
  obtain ⟨hF, hG, rfl⟩ := filter_runs hrun
  obtain ⟨hb, hk, hmb, ⟨hfw, -, -⟩, hpb, hcf, hpr, -, hsa, hoa, -, -⟩ := h
  have hK := filterKeepDecl_drops (filterCG s p) p ps k
  exact ⟨hb.filterT hK hF hG hT,startFactoryFacts_of_factory_eq hF hk, hmb.filter,
    hfw.filter hK hF, hpb.filter,
    hcf.filter hK hb.procNames hF, hpr.filter hK hF, hsa.filter hK hb.procNames hF,
    hoa.filter hF⟩

/-- **A filter run caches a call graph in its output state**, so its output state is outside the
    typed segment, which caches none. -/
theorem filter_caches {ps : List String} {k : Bool} {s s' : Transform.CoreTransformState}
    {p p' : Program} (h : (filterProceduresPipelinePhase ps k).Runs s p s' p') :
    s'.cachedAnalyses.callGraph ≠ none := by
  obtain ⟨b, h⟩ := h
  have he := congrArg (·.2.cachedAnalyses.callGraph) h
  simp only at he
  rw [← he]
  exact Option.some_ne_none _

/-- **The call graph a filter run caches**: the graph `cg` it reads, with the entries and the edges
    of the names it does not need (`filterNeeded`) removed. -/
@[expose] def filterCacheCG (cg : CallGraph) (ps : List String) : CallGraph :=
  let r (m : Std.HashMap String (Std.HashMap String Nat)) :=
    (m.filter fun k _ => filterNeeded cg ps k).map fun _ v => v.filter fun k _ => filterNeeded cg ps k
  { callees := r cg.callees, callers := r cg.callers }

/-- **A filter run caches the graph it reads restricted to the names it needs.** -/
theorem filter_caches_eq {ps : List String} {k : Bool} {s s' : Transform.CoreTransformState}
    {p p' : Program} (h : (filterProceduresPipelinePhase ps k).Runs s p s' p') :
    s'.cachedAnalyses.callGraph = some (filterCacheCG (filterCG s p) ps) := by
  exact h.elim fun b h => (congrArg (·.2.cachedAnalyses.callGraph) h).symm

/-- **The invariant of the totalized segment after a filter.** -/
theorem filter_post_totalized {moreFns : Lambda.Factory CoreLParams}
    {ps : List String}
    {k : Bool} {s s' : Transform.CoreTransformState} {p p' : Program}
    (h : Inv moreFns .totalized s p)
    (hrun : (filterProceduresPipelinePhase ps k).Runs s p s' p') :
    Inv moreFns .totalized s' p' := by
  have hT := filter_runs_trusted hrun
  obtain ⟨hF, hG, rfl⟩ := filter_runs hrun
  obtain ⟨hb, hk, hsa, hmb, ⟨hfw, hops, hsig, hfa, hall, hpao⟩, hcfg, hnc, hpb, hpr, hct, hpd,
    hTy⟩ := h
  have hK := filterKeepDecl_drops (filterCG s p) p ps k
  have hs : ∀ d ∈ p.decls.filter (filterKeepDecl (filterCG s p) p ps k), d ∈ p.decls :=
    fun d hd => (List.mem_filter.1 hd).1
  exact ⟨hb.filterT hK hF hG hT,startFactoryFacts_of_factory_eq hF hk,
    hsa.filter hK hb.procNames hF, hmb.filter,
    ⟨hfw.filter hK hF, hops.of_sub_own hs, hsig.of_sub fun d hd _ _ => hs d hd,
      hfa.of_sub fun d hd _ _ => hs d hd, hall.of_sub hs, fun q md hq => hpao q md (hs _ hq)⟩,
    all_filter_of_all hcfg, all_filter_of_all hnc, hpb.filter,
    hpr.filter hK hF, hct.filter hK hF, hpd.filter hK hF, hTy.filter hK hF fun q md hq _ x hx => by
      rw [calledProcedureNames_of_noCalls hcfg hnc hq] at hx; cases hx⟩

/-! ## The filters keep the procedures they name -/

/-- The members of `l.uniq` are those of `l`. -/
theorem mem_uniq_iff {α : Type} [DecidableEq α] {a : α} : ∀ {l : List α}, a ∈ l.uniq ↔ a ∈ l
  | [] => by simp [List.uniq]
  | b :: l => by
    simp only [List.uniq]
    split
    · rename_i h
      rw [mem_uniq_iff] at h ⊢
      exact ⟨List.mem_cons_of_mem _, fun h' => (List.mem_cons.1 h').elim (· ▸ h) id⟩
    · simp only [List.mem_cons, mem_uniq_iff]

/-- A declaration list with a procedure named `n` has a procedure lookup by `n`. -/
private theorem find?_go_isSome {n : String} :
    ∀ {ds : List Decl} {d : Decl}, d ∈ ds → IsProcNamed n d →
      (Program.find?.go .proc ⟨n, ()⟩ ds).isSome
  | e :: ds, d, hd, hn => by
    simp only [Program.find?.go]
    split
    · rfl
    · rename_i hc
      rcases List.mem_cons.1 hd with rfl | hd
      · obtain ⟨hk, hnames⟩ := procNamed_names hn
        rcases d with _ | _ | _ | _ | ⟨q, md⟩ | _ | _ <;> simp [IsProcNamed] at hn
        simp [Decl.kind, Decl.name, ident_eq_of_name (y := ⟨n, ()⟩) hn] at hc
      · exact find?_go_isSome hd hn

/-- A filter output finds by name a procedure of the input that it keeps. -/
theorem findProcByString?_filter_isSome {K : Decl → Bool} {p : Program} {q : Procedure}
    {md : Imperative.MetaData Expression} {n : String} (hm : Decl.proc q md ∈ p.decls)
    (hqn : IsProcNamed n (.proc q md)) (hK : K (.proc q md) = Bool.true) :
    (({ p with decls := p.decls.filter K } : Program).findProcByString? n).isSome := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1
    (find?_go_isSome (List.mem_filter.2 ⟨hm, hK⟩) hqn)
  have hk := Program.find?_kind (p := { p with decls := p.decls.filter _ }) hd
  rcases d with _ | _ | _ | _ | ⟨q', md'⟩ | _ | _ <;> simp [Decl.kind] at hk
  simp [Program.findProcByString?, Program.find?, hd, Decl.getProc?]

/-- A filter keeps a procedure named among the targets and their callees in its call graph. -/
theorem filterKeepDecl_of_needed {cg : CallGraph} {p : Program} {ps : List String} {b : Bool}
    {q : Procedure} {md : Imperative.MetaData Expression}
    (h : q.header.name.name ∈ ps ++ cg.getAllCalleesClosure ps) :
    filterKeepDecl cg p ps b (.proc q md) = Bool.true := by
  simp only [filterKeepDecl, filterKeepProc, Bool.or_eq_true]
  exact .inl (binSearch_qsort_of_mem (mem_uniq_iff.2 h))

/-! ## Procedure lookups that agree on the callees -/

/-- **A command run carries to a lookup that extends the lookup it reads**: when every procedure
    `π₁` finds `π₂` finds too, every run of a command under `π₁` is one under `π₂`. -/
theorem evalCommandE_mono {π₁ π₂ : String → Option Procedure}
    (hπ : ∀ n q, π₁ n = some q → π₂ n = some q) {fac : Expression.Factory}
    {σ σ' : CoreStore} {c : Command} {evs : Trace Expression}
    (h : EvalCommandE π₁ fac σ c σ' evs) : EvalCommandE π₂ fac σ c σ' evs := by
  have hc : ∀ {n tyArgs p}, Imperative.Calls.typeInstantiatedCallee π₁ n tyArgs = some p →
      Imperative.Calls.typeInstantiatedCallee π₂ n tyArgs = some p := by
    intro n tyArgs p h
    obtain ⟨q, hq, hi⟩ := Option.bind_eq_some_iff.1 h
    exact Option.bind_eq_some_iff.2 ⟨q, hπ n q hq, hi⟩
  induction h using Imperative.EvalCmdExtE.induct with
  | cmd_sem h => exact .cmd_sem h
  | call_sem hcallee hno hentry _ hexit ih =>
    refine .call_sem (hc hcallee) hno hentry ?_ hexit
    rcases ih with ⟨ss, ρ', opq, hb, hs, hr⟩ | ⟨g, ρ', opq, hb, hs, hr⟩
    · rw [hb, ← hs]
      exact Imperative.BigStepE.structured
        (Imperative.StepStmtStarE.imp (fun _ _ _ _ _ h => h.2) hr)
    · rw [hb, ← hs]
      exact Imperative.BigStepE.cfg
        (ReflTransTrace.imp (fun _ _ _ h => Imperative.StepCFGE.imp
          (fun _ _ _ _ _ h => h.2) h) hr)
  | call_abstract_sem hcallee hb hentry hhavoc hexit =>
    exact .call_abstract_sem (hc hcallee) hb hentry hhavoc hexit

/-- Runs of statements under a lookup carry to a lookup that extends it. -/
private theorem coreBlock_traceStar_mono {π π' : String → Option Procedure}
    (hπ : ∀ n q, π' n = some q → π n = some q) {c c' : Imperative.Config Expression Command}
    {t : List (Imperative.Event Expression)}
    (h : (Core.Logic.EventLang.coreBlock π').traceStar c t c') :
    (Core.Logic.EventLang.coreBlock π).traceStar c t c' :=
  ReflTransTrace.imp (fun _ _ _ h => Imperative.StepStmtE.imp
    (fun _ _ _ _ _ => evalCommandE_mono hπ) h) h

/-- A triple over a block under a lookup gives the triple under a lookup it extends. -/
private theorem tripleWith_coreBlock_mono {π π' : String → Option Procedure}
    (hπ : ∀ n q, π' n = some q → π n = some q) {I : Imperative.ConditionInterp Expression}
    {params : Core.Logic.InitEnvWFParams} {Pre Post : Imperative.Env Expression → Prop}
    {ss : Statements}
    (h : Strata.Logic.Hoare.TripleWith (Core.Logic.EventLang.coreBlock π) I params Pre ss Post) :
    Strata.Logic.Hoare.TripleWith (Core.Logic.EventLang.coreBlock π') I params Pre ss Post := by
  intro ρ₀ hpre hinit
  obtain ⟨h1, h2⟩ := h ρ₀ hpre hinit
  exact ⟨fun cfg tr hr => h1 cfg tr (coreBlock_traceStar_mono hπ hr), fun ρ' tr ht hr =>
    h2 ρ' tr (ht.imp (coreBlock_traceStar_mono hπ) (Exists.imp fun _ =>
      coreBlock_traceStar_mono hπ)) hr⟩

/-- A triple over a CFG under a lookup gives the triple under a lookup it extends. -/
private theorem tripleWith_coreCFG_mono {π π' : String → Option Procedure}
    (hπ : ∀ n q, π' n = some q → π n = some q) {I : Imperative.ConditionInterp Expression}
    {params : Core.Logic.InitEnvWFParams} {Pre Post : Imperative.Env Expression → Prop}
    {g : Core.DetCFG}
    (h : Strata.Logic.Hoare.TripleWith (Core.Logic.EventLang.coreCFG π) I params Pre g Post) :
    Strata.Logic.Hoare.TripleWith (Core.Logic.EventLang.coreCFG π') I params Pre g Post := by
  have hst : ∀ {c t c'}, (Core.Logic.EventLang.coreCFG π').traceStar c t c' →
      (Core.Logic.EventLang.coreCFG π).traceStar c t c' :=
    ReflTransTrace.imp (fun _ _ _ h => Imperative.StepCFGE.imp (EvalCmd := EvalCommandE π')
      (fun _ _ _ _ _ => evalCommandE_mono hπ) h)
  intro ρ₀ hpre hinit
  obtain ⟨h1, h2⟩ := h ρ₀ hpre hinit
  exact ⟨fun cfg tr hr => h1 cfg tr (hst hr), fun ρ' tr ht hr =>
    h2 ρ' tr (ht.imp hst (Exists.imp fun _ => hst)) hr⟩

/-- Among procedures with distinct names, a filter output's lookup is the input's wherever it
    finds a procedure. -/
theorem filter_lookup_sub {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K) {p : Program}
    (hnd : p.ProcNamesUnique) :
    ∀ n q, ({ p with decls := p.decls.filter K } : Program).findProcByString? n = some q →
      p.findProcByString? n = some q :=
  fun _ _ hq => (findProcByString?_filter hK (filter_keeps_named hnd hq)) ▸ hq

/-- **A procedure's contract carries forward through a filter**: among procedures with distinct
    names, when the filter keeps every procedure named `n`, the contract of `n` in the input
    gives the one in the output, whose runs are runs of the input. -/
theorem contractTripleOver_filter_forward {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K)
    {base : Lambda.Factory CoreLParams} {p : Program} {params : Core.Logic.InitEnvWFParams}
    {n : String} (hnd : p.ProcNamesUnique)
    (hn : ∀ d ∈ p.decls, IsProcNamed n d → K d = Bool.true)
    (h : contractTripleOverStd base p params n) :
    contractTripleOverStd base { p with decls := p.decls.filter K } params n := by
  obtain ⟨q, hq, hT⟩ := h
  refine ⟨q, (findProcByString?_filter hK hn).trans hq, fun tys qi hi => ?_⟩
  obtain ⟨hty, hb⟩ := hT tys qi hi
  refine ⟨hty, ?_⟩
  rw [declsBeforeProcedure_filter hn, foldl_addToRuntimeFactory_filter hK]
  have hπ := filter_lookup_sub hK hnd
  revert hb
  cases qi.body with
  | structured bss opq =>
    exact fun hb ρ₀ hpre hinit => tripleWith_coreBlock_mono hπ hb ρ₀
      ⟨hpre.1, (axiomsBefore_filter hK hn ρ₀).1 hpre.2.1, hpre.2.2⟩ hinit
  | cfg g opq =>
    exact fun hb ρE ρ₀ hpre hinit => tripleWith_coreCFG_mono hπ (hb ρE) ρ₀
      ⟨⟨hpre.1.1, (axiomsBefore_filter hK hn ρ₀).1 hpre.1.2.1, hpre.1.2.2⟩, hpre.2⟩ hinit
  | abstract => exact fun _ => trivial

/-- **The specification of a procedure carries forward through a filter**, among procedures with
    distinct names. -/
theorem entrySpecHolds_proc_filter_forward {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K)
    {keep : AssertId Expression → Prop} {base : Lambda.Factory CoreLParams} {p : Program}
    {n : String} (hnd : p.ProcNamesUnique) (h : EntrySpecHolds keep base p (.proc n)) :
    EntrySpecHolds keep base { p with decls := p.decls.filter K } (.proc n) := by
  intro q hq params
  have hn := filter_keeps_named hnd hq
  exact contractTripleOver_filter_forward hK hnd hn
    (h q ((findProcByString?_filter hK hn).symm.trans hq) params)

/-- **The free preconditions of reached calls carry forward through a filter**, among procedures
    with distinct names: the output's runs and callees are the input's. -/
theorem freeRequiresHold_filter {K : Decl → Bool} (hK : DropsOnlyProcsLemmas K)
    {base : Lambda.Factory CoreLParams} {p : Program} (hnd : p.ProcNamesUnique)
    (h : FreeRequiresHold base p) :
    FreeRequiresHold base { p with decls := p.decls.filter K } := by
  intro n q hq tys qi hi bss opq hb params ρ₀ hstd hpre hax hinit trace cfg hrun m tyArgs callArgs
    md callee σAO hact hcallee
  have hn := filter_keeps_named hnd hq
  have hπ := filter_lookup_sub hK hnd
  rw [declsBeforeProcedure_filter hn, runtimeFactoryOf_filter hK] at hpre
  refine h n q ((findProcByString?_filter hK hn).symm.trans hq) tys qi hi bss opq hb params ρ₀
    hstd hpre ((axiomsBefore_filter hK hn ρ₀).1 hax) hinit trace cfg
    (coreBlock_traceStar_mono hπ hrun) m tyArgs callArgs md callee σAO hact ?_
  obtain ⟨q', hq', hi'⟩ := Option.bind_eq_some_iff.1 hcallee
  exact Option.bind_eq_some_iff.2 ⟨q', hπ m q' hq', hi'⟩

/-- **A procedure filter keeps the procedures it names** (`FilterKeepsListed`). -/
theorem filterKeepsListed_holds (ps : List String) (b : Bool) : FilterKeepsListed ps b := by
  intro s p s' p' hrun n hn hs
  obtain ⟨-, -, rfl⟩ := filter_runs hrun
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨md, hm, hqn⟩ := findProcByString?_decl hq
  have hqn' : q.header.name.name = n := hqn
  exact findProcByString?_filter_isSome hm hqn
    (filterKeepDecl_of_needed (List.mem_append_left _ (hqn' ▸ hn)))

/-! ## The second filter -/

/-- **The second `--procedures` filter is sound** (`FilterProceduresSecondSound`). -/
theorem filterProceduresSecond_holds (ps : List String) :
    FilterProceduresSecondSound ps := by
  refine ⟨⟨?_, fun s p s' p' h hrun => filter_post_totalized h hrun⟩,
    filterKeepsListed_holds ps _⟩
  intro s p s' p' hpre hrun
  obtain ⟨hb, -, -, -, -, hcfg, hnc, -, -⟩ := hpre
  exact filter_routes_callFree s p s' p' ⟨hnc, hcfg, hb.procNames⟩ hrun

end Core.Specification.Analysis.WPPipeline
end
