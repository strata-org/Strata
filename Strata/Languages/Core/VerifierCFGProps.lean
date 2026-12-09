/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.VerifierProps
public import Strata.Languages.Core.CFGLinksProps
public import Strata.Languages.Core.CFGSymExecLinkProps
import all Strata.Languages.Core.Verifier
import all Strata.Languages.Core.PipelinePhase
import all Strata.Languages.Core.PipelineUnitChain
import all Strata.Languages.Core.CFGLinks
import all Strata.Languages.Core.CFGSymExecLink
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
import all Strata.Transform.NondetElim
import all Strata.Transform.PrecondElim
import all Strata.Transform.SeparateVarNames
import all Strata.Transform.TerminationCheckPhase
import all Strata.Transform.SeqTotalize
import all Strata.Transform.Simplify
import all Strata.Transform.BetaReduce
import all Strata.Transform.ContextualRewrite
import all Strata.Transform.LambdaLift
import all Strata.DL.Imperative.Counterexample.Pipeline
import Strata.DL.Imperative.Counterexample.PipelineProps
import all Strata.Languages.Core.PipelineVerifySound
import Strata.Languages.Core.PipelineRunRecordsProps
import Strata.Languages.Core.ProgramProps
import Strata.Languages.Core.ObligationExtractionProps
import Strata.Languages.Core.Counterexample.ValuationToRunProducerProps
import Strata.Languages.Core.Counterexample.BackLinkTargetProps

/-! # End-to-end soundness of a lifted CFG counterexample

Under `--vcgen symexec`, a check that a procedure with a CFG body holds lifts from the
obligation program through the statement back-links of the phases after symbolic execution,
across symbolic execution to the procedure's bracketed CFG (its cross carrier), and up through
the CFG back-links of the phases before it (`VCResult.liftAcross?`,
`CexLift.composeAcrossRuntime`). This module proves that lift sound on the production pipeline:
the outcome it reconstructs is valid at the bracketed CFG of the procedure in the program type
checking returns, where the linked phases start. Hoisting the choices of nondeterministic
`goto`s (`hoistNondetChoices`) runs before type checking without a back-link, since the type
checker rejects a declaration in a CFG block on a cycle (`checkNoLoopInits`). Trusted, not proved:
hoisting keeps the meaning of each nondeterministic `goto` (a choice made afresh each time it
runs), so a failing run of the hoisted program is a failing run of the program as written.
A check that no CFG procedure holds takes the statement lift, which the
statement theorems cover (`verify_counterexample_sound_statement`).

Key theorems:
* `CFGLinks.cfgLevelsOKT_above`: the CFG back-links of a chained run of phases whose links are
  direct (with or without an extended factory), guarded identity, precondition elimination, CFG
  loop elimination or call elimination links are valid at every level (`CexLift.LevelsOKT`),
  for a lift that starts at the bracketed CFG of a procedure in the last output; the first
  level lifts at the bracketed CFG of the procedure it names in the first input;
* `CFGSymExecLink.crossLink_sourceUnit`: the cross carrier lifts at the bracketed CFG, in the
  explorer's input, of the procedure it names;
* `splitAtCross_records`: the carriers of records with one cross carrier split at it into the
  CFG back-links before it and the statement back-links after it;
* `coreLinkedPhases_symExec_split`: under `--vcgen symexec` the run's carriers split at
  symbolic execution;
* `CFGCross.crossAt_eq`: the cross `liftAcross?` computes from one rerun is the cross
  carrier's lift;
* `VCResult.liftAcross?_reconstructedCFG`: a CFG outcome `liftAcross?` reconstructs is empty or
  the lift across the split carriers;
* `verify_counterexample_sound_cfg`: the end-to-end statement for CFG outcomes;
* `verify_counterexample_sound_cfg_claim`: a CFG claim the lift reports is valid for the target
  at the top (for an assertion: its strict replay fails it on a feasible path), starts with an
  empty store, and, with the premises of `CFGSourceReplay.core_cfgReplaySound`, is a reference
  run of the CFG semantics that fails it (for a walk target: reaches it failing,
  `CFGTarget.Reached`);
* `verify_counterexample_sound_cfg_claim_callFree`: at a procedure without calls, the start
  premises of that reference run hold, leaving `Calls.ProcsOk` and the factory premises;
* `VCResult.liftWithCarriers_of_none`, `verify_counterexample_sound_statement`: a check no CFG
  procedure holds takes the statement lift, valid as `verify_counterexample_sound_pipeline`
  states. -/

namespace Core

open Imperative
open Imperative.StmtLift hiding CexValidity
open Core.StmtLift
open Core.CFGSourceReplay (CFGTarget)

public section

/-! ## Generic facts -/

/-- A prefix of chained records is chained. -/
private theorem PhaseRecord.Chained.append_left :
    ∀ (a b : List PhaseRecord), PhaseRecord.Chained (a ++ b) → PhaseRecord.Chained a
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: r' :: a, b, h => ⟨h.1, PhaseRecord.Chained.append_left (r' :: a) b h.2⟩

/-- In chained records `a ++ s :: b`, the last record of `a` ran to the input of `s`. -/
private theorem PhaseRecord.Chained.last_output :
    ∀ (a : List PhaseRecord) (s : PhaseRecord) (b : List PhaseRecord),
      PhaseRecord.Chained (a ++ s :: b) → ∀ r ∈ a.getLast?, r.output = s.input
  | [], _, _, _ => by simp
  | [r], s, b, h => by
    intro x hx
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact h.1
  | r :: r' :: a, s, b, h => by
    intro x hx
    exact PhaseRecord.Chained.last_output (r' :: a) s b h.2 x
      (by simpa [List.getLast?_cons_cons] using hx)

/-! ## The units of CFG back-links -/

namespace CFGLinks

/-- `unitOf` is empty (`isEmpty`) only when it is the empty CFG: a bracketed CFG has blocks. -/
private theorem unitOf_eq_empty_of_isEmpty (p : Program) (n : Option String)
    (h : CexLift.LiftUnit.isEmpty (unitOf p n) = true) : unitOf p n = CexLift.LiftUnit.empty := by
  unfold unitOf at h ⊢
  split
  · split
    · rename_i hb
      simp only [hb, CFGLoopElim.bracketed, CFGLoopElim.withEntryBlock, CexLift.LiftUnit.isEmpty,
        List.isEmpty_cons, Bool.false_eq_true] at h
    · rfl
  · rfl

/-- The unit of the procedure name a linked CFG carrier passes up is the unit it lifts at: the
    name becomes `none` only at an empty unit. -/
private theorem unitOf_passUp (p : Program) (n : Option String) :
    unitOf p (if CexLift.LiftUnit.isEmpty (unitOf p n) then none else n) = unitOf p n := by
  split
  · rename_i h
    rw [unitOf_eq_empty_of_isEmpty p n h]
    rfl
  · rfl

/-- **A CFG back-link of a phase before symbolic execution**: the direct link, the guarded
    identity, precondition elimination's link, CFG loop elimination's link, call elimination's
    link, or the direct link with a factory extension that keeps a factory well formed, for the
    phase run from `input` to `output`. -/
def AboveSymExec (l : CFGBackLink) (input output : Program) : Prop :=
  ∃ name, l = directCexLink name input ∨ l = unchangedOrDirectCexLink name input output ∨
    l = precondElimCexLink name input output ∨ l = loopElimCexLink name input output ∨
    l = CFGLinks.callElimCexLink name input output ∨
    ∃ ext : Lambda.Factory CoreLParams → Lambda.Factory CoreLParams,
      (∀ F, FactoryOK F → FactoryOK (ext F)) ∧ l = directCexLinkWith ext name input

/-- **The CFG back-links before symbolic execution are valid at every level.** Along chained
    records `rs` whose CFG back-links are those of phases before symbolic execution
    (`AboveSymExec`), ending at `q`, the CFG lift that starts below them at the bracketed CFG of
    the procedure `n0` in `q`, for the target `t`, is valid at every level (`CexLift.LevelsOKT`),
    and its first level lifts at the bracketed CFG, in the first record's input (`q` when there
    are no records), of the procedure the levels name there. -/
theorem cfgLevelsOKT_above (π : String → Option Procedure) (t : CFGTarget) (n0 : Option String)
    (q : Program) : ∀ rs : List PhaseRecord, PhaseRecord.Chained rs →
    (∀ r ∈ rs, AboveSymExec r.cfgCarriers.link r.input r.output) →
    (∀ r ∈ rs.getLast?, r.output = q) →
    CexLift.LevelsOKT Imperative.CFGLift.isTopLevelAt CFGLift.CexWF (CFGTarget.validity π) π
        (unitOf q n0) t n0 (rs.map (·.cfgCarriers.link)) ∧
      (CexLift.runtimeUnits t n0 (rs.map (·.cfgCarriers.link))).headD (unitOf q n0) =
        unitOf ((rs.head?.map (·.input)).getD q)
          (CexLift.runtimeState t n0 (rs.map (·.cfgCarriers.link))).2
  | [], _, _, _ => ⟨trivial, rfl⟩
  | r :: rs', hch, hgood, hlast => by
    have hch' : PhaseRecord.Chained rs' := by
      cases rs' with
      | nil => trivial
      | cons _ _ => exact hch.2
    have hlast' : ∀ x ∈ rs'.getLast?, x.output = q := by
      cases rs' with
      | nil => simp
      | cons r' rs'' => intro x hx; exact hlast x (by simpa [List.getLast?_cons_cons] using hx)
    have hnext : (rs'.head?.map (·.input)).getD q = r.output := by
      cases rs' with
      | nil => exact (hlast r rfl).symm
      | cons r' _ => exact hch.1.symm
    obtain ⟨ih, ihu⟩ := cfgLevelsOKT_above π t n0 q rs' hch'
      (fun x hx => hgood x (List.mem_cons_of_mem _ hx)) hlast'
    rw [hnext] at ihu
    simp only [List.map_cons, List.head?_cons, Option.map_some, Option.getD_some]
    generalize rs'.map (·.cfgCarriers.link) = L at ih ihu
    generalize hs : CexLift.runtimeState t n0 L = s at ihu
    obtain ⟨s1, s2⟩ := s
    obtain ⟨name, hl | hl | hl | hl | hl | ⟨ext, hext, hl⟩⟩ := hgood r List.mem_cons_self
    · rw [hl]
      refine ⟨⟨directCexLink_preserves _ _ _ _ _ _ _, ih⟩, ?_⟩
      simp only [CexLift.runtimeUnits, CexLift.runtimeState, hs, directCexLink, List.headD_cons]
      exact (unitOf_passUp _ _).symm
    · rw [hl]
      refine ⟨⟨unchangedOrDirectCexLink_preserves _ _ _ _ _ _ _ _ fun h => ?_, ih⟩, ?_⟩
      · simp only [CexLift.runtimeUnits, hs, unchangedOrDirectCexLink, List.headD_cons] at h ⊢
        rw [ihu, h]
      · simp only [CexLift.runtimeUnits, CexLift.runtimeState, hs, unchangedOrDirectCexLink,
          List.headD_cons]
        exact (unitOf_passUp _ _).symm
    · rw [hl]
      refine ⟨⟨precondElimCexLink_preserves _ _ _ _ _ _ _ _, ih⟩, ?_⟩
      simp only [CexLift.runtimeUnits, CexLift.runtimeState, hs, precondElimCexLink,
        List.headD_cons]
      exact (unitOf_passUp _ _).symm
    · rw [hl]
      refine ⟨⟨loopElimCexLink_preserves _ _ _ _ _ _ _ _, ih⟩, ?_⟩
      simp only [CexLift.runtimeUnits, CexLift.runtimeState, hs, loopElimCexLink,
        List.headD_cons]
      exact (unitOf_passUp _ _).symm
    · rw [hl]
      refine ⟨⟨callElimCexLink_preserves _ _ _ _ _ _ _ _, ih⟩, ?_⟩
      simp only [CexLift.runtimeUnits, CexLift.runtimeState, hs, CFGLinks.callElimCexLink,
        List.headD_cons]
      exact (unitOf_passUp _ _).symm
    · rw [hl]
      refine ⟨⟨directCexLinkWith_preserves hext _ _ _ _ _ _ _, ih⟩, ?_⟩
      simp only [CexLift.runtimeUnits, CexLift.runtimeState, hs, directCexLinkWith,
        List.headD_cons]
      exact (unitOf_passUp _ _).symm

end CFGLinks

/-! ## The unit of the cross carrier -/

namespace CFGSymExecLink

/-- A fold whose every step adds only `p` to the arrays of a map gives a map whose members are
    members of the start map or `p`. -/
private theorem foldl_adds_only {α : Type} (p : Procedure)
    (add : Std.HashMap String (Array Procedure) → α → Std.HashMap String (Array Procedure))
    (hadd : ∀ m c l y, y ∈ (add m c).getD l #[] → y ∈ m.getD l #[] ∨ y = p) :
    ∀ (cs : List α) (m : Std.HashMap String (Array Procedure)) (l : String) (y : Procedure),
      y ∈ (cs.foldl add m).getD l #[] → y ∈ m.getD l #[] ∨ y = p
  | [], _, _, _, h => Or.inl h
  | c :: cs, m, l, y, h => by
    rcases foldl_adds_only p add hadd cs (add m c) l y h with h | h
    · exact hadd m c l y h
    · exact Or.inr h

/-- `y` is the first procedure of its name in `ps`. -/
def FirstOfName (ps : List Procedure) (y : Procedure) : Prop :=
  ∃ a b, ps = a ++ y :: b ∧ ∀ z ∈ a, z.header.name.name ≠ y.header.name.name

/-- The first procedure of a name stays the first one when procedures are appended. -/
private theorem FirstOfName.append {ps : List Procedure} {y : Procedure} (h : FirstOfName ps y)
    (more : List Procedure) : FirstOfName (ps ++ more) y := by
  obtain ⟨a, b, rfl, ha⟩ := h
  exact ⟨a, b ++ more, by simp, ha⟩

/-- The first procedure of a name among a program's procedures is the one
    `Program.findProcByString?` finds by that name. -/
private theorem findProcByString?_of_first (input : Program) (y : Procedure)
    (h : FirstOfName (CFGSourceReplay.procsOf input) y) :
    input.findProcByString? y.header.name.name = some y := by
  obtain ⟨a, b, hab, ha⟩ := h
  unfold Program.findProcByString? Program.find?
  unfold CFGSourceReplay.procsOf at hab
  generalize input.decls = ds at hab
  induction ds generalizing a with
  | nil => simp at hab
  | cons d ds ih =>
    rw [Program.find?_go_cons]
    cases d
    case proc q md =>
      simp only [List.filterMap_cons] at hab
      cases a with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hab
        obtain ⟨rfl, -⟩ := hab
        have : q.header.name = ⟨q.header.name.name, ()⟩ := by cases q.header.name; rfl
        simp [Decl.kind, Decl.name, ← this, Decl.getProc?]
      | cons z a =>
        simp only [List.cons_append, List.cons.injEq] at hab
        obtain ⟨rfl, hab⟩ := hab
        have hne : (q.header.name == (⟨y.header.name.name, ()⟩ : Expression.Ident)) = false := by
          have hq := ha q List.mem_cons_self
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro heq
          exact hq (by rw [heq])
        simp only [Decl.kind, Decl.name, hne, Bool.and_false, Bool.false_eq_true, ite_false]
        exact ih a (fun x hx => ha x (List.mem_cons_of_mem _ hx)) hab
    all_goals
      simp only [List.filterMap_cons] at hab
      simp only [Decl.kind]
      exact ih a ha hab

/-- **The procedures `cfgProcsByLabel` lists have CFG bodies and are found by name**: each is
    a procedure of the program with a CFG body, the first of its name, so
    `Program.findProcByString?` finds it. -/
private theorem cfgProcsByLabel_mem (input : Program) (l : String) (y : Procedure)
    (hy : y ∈ (cfgProcsByLabel input).getD l #[]) :
    (∃ g md, y.body = .cfg g md) ∧ input.findProcByString? y.header.name.name = some y := by
  let Inv (pre : List Procedure)
      (st : Std.HashMap String (Array Procedure) × Std.HashSet String) : Prop :=
    (∀ l y, y ∈ st.1.getD l #[] → (∃ g md, y.body = .cfg g md) ∧ FirstOfName pre y) ∧
      ∀ nm, st.2.contains nm = true ↔ ∃ z ∈ pre, z.header.name.name = nm
  unfold cfgProcsByLabel at hy
  have key : ∀ (L pre : List Procedure) st, Inv pre st → Inv (pre ++ L)
      (L.foldl (fun st p =>
        let pn := p.header.name.name
        if st.2.contains pn then st else
        match p.body with
        | .cfg cfg _ =>
          ((CFGSourceReplay.cmdsOf (CFGLoopElim.bracketed p cfg)).foldl
            (fun (m : Std.HashMap String (Array Procedure)) (c : Command) => match c with
              | .cmd (.assert l _ _) | .cmd (.cover l _ _) =>
                let ps := m.getD l #[]
                if (ps.back?.map (·.header.name.name)) == some pn then m
                else m.insert l (ps.push p)
              | _ => m) st.1,
            st.2.insert pn)
        | _ => (st.1, st.2.insert pn)) st) := by
    intro L
    induction L with
    | nil => intro pre st h; simpa using h
    | cons p L ih =>
      intro pre st h
      rw [List.foldl_cons, show pre ++ p :: L = (pre ++ [p]) ++ L by simp]
      apply ih
      obtain ⟨hm, hs⟩ := h
      by_cases hc : st.2.contains p.header.name.name = true
      · simp only [hc, ite_true]
        refine ⟨fun l y hy => ?_, fun nm => ?_⟩
        · obtain ⟨hb, hf⟩ := hm l y hy
          exact ⟨hb, hf.append [p]⟩
        · rw [hs nm]
          constructor
          · rintro ⟨z, hz, hzn⟩
            exact ⟨z, List.mem_append_left _ hz, hzn⟩
          · rintro ⟨z, hz, hzn⟩
            rcases List.mem_append.1 hz with hz | hz
            · exact ⟨z, hz, hzn⟩
            · simp only [List.mem_singleton] at hz
              subst hz
              exact (hs _).1 (hzn ▸ hc)
      · simp only [hc, Bool.false_eq_true, ite_false]
        have hfirst : FirstOfName (pre ++ [p]) p :=
          ⟨pre, [], rfl, fun z hz hzn => hc ((hs _).2 ⟨z, hz, hzn⟩)⟩
        have hseen : ∀ nm, (st.2.insert p.header.name.name).contains nm = true ↔
            ∃ z ∈ pre ++ [p], z.header.name.name = nm := by
          intro nm
          rw [Std.HashSet.contains_insert, Bool.or_eq_true, hs nm, beq_iff_eq]
          constructor
          · rintro (h | ⟨z, hz, hzn⟩)
            · exact ⟨p, by simp, h⟩
            · exact ⟨z, List.mem_append_left _ hz, hzn⟩
          · rintro ⟨z, hz, hzn⟩
            rcases List.mem_append.1 hz with hz | hz
            · exact Or.inr ⟨z, hz, hzn⟩
            · simp only [List.mem_singleton] at hz
              subst hz
              exact Or.inl hzn
        split
        · rename_i cfg md hbody
          refine ⟨fun l y hy => ?_, hseen⟩
          rcases foldl_adds_only p _ (fun m c l y hy => by
              split at hy
              all_goals first
                | exact Or.inl hy
                | (split at hy
                   · exact Or.inl hy
                   · rw [Std.HashMap.getD_insert] at hy
                     split at hy
                     · simp only [Array.mem_push] at hy
                       rcases hy with hy | hy
                       · rename_i heq
                         exact Or.inl (by rw [beq_iff_eq] at heq; rw [← heq]; exact hy)
                       · exact Or.inr hy
                     · exact Or.inl hy))
              _ _ l y hy with hy | rfl
          · obtain ⟨hb, hf⟩ := hm l y hy
            exact ⟨hb, hf.append [p]⟩
          · exact ⟨⟨cfg, md, hbody⟩, hfirst⟩
        · refine ⟨fun l y hy => ?_, hseen⟩
          obtain ⟨hb, hf⟩ := hm l y hy
          exact ⟨hb, hf.append [p]⟩
  have hkey := key (CFGSourceReplay.procsOf input) [] (∅, ∅)
    ⟨fun l y hy => by simp at hy, fun nm => by simp⟩
  obtain ⟨hb, hf⟩ := hkey.1 l y hy
  exact ⟨hb, findProcByString?_of_first input y (by simpa using hf)⟩

/-- The holder `holder?` finds is one of the procedures the holders list for the check's
    label. -/
private theorem holder?_mem {hs : Holders} {runs : Thunk Runs} {a : AssertId Expression}
    {h : Procedure × SymExec.Result × SymExec.PcTrie} (hh : holder? hs runs a = some h) :
    h.1 ∈ hs.cfgByLabel.getD a.label #[] := by
  unfold holder? at hh
  simp only [bind, Option.bind] at hh
  split at hh <;> (try simp only [guard] at hh) <;> (try split at hh) <;> (try cases hh)
  all_goals
    rename_i hx
    obtain ⟨l1, p, l2, hl, -, hp, -⟩ := List.filterMap_eq_cons_iff.1 hx
    have hpm : p ∈ (hs.cfgByLabel.getD a.label #[]).toList := by rw [hl]; simp
    have hhp : h.1 = p := by
      split at hp
      · cases hp
      · simp only at hp
        split at hp
        · cases hp
        · simp only [pure, Option.some.injEq] at hp
          rw [← hp]
    rw [hhp]
    exact Array.mem_toList_iff.1 hpm

/-- **The cross carrier lifts at the unit of the procedure it names.** For holders read off the
    explorer's input `q` (`cfgProcsByLabel q`), the unit the cross carrier lifts at is the
    bracketed CFG in `q` of the procedure it names (`CFGLinks.unitOf`). -/
theorem crossLink_sourceUnit (name : String) (inputId : AssertId Expression → AssertId Expression)
    (q : Program) (holders : Thunk Holders) (hh : holders.get.cfgByLabel = cfgProcsByLabel q)
    (runs : Thunk Runs) (isCover : Bool) (t : Target) (n : Option String) :
    (crossLink name inputId holders runs isCover).sourceUnit t n =
      CFGLinks.unitOf q ((crossLink name inputId holders runs isCover).rename t n) := by
  simp only [crossLink]
  cases t with
  | assert a =>
    cases hx : holderOf? inputId holders.get runs (.assert a) with
    | none => rfl
    | some h =>
      obtain ⟨p, r, tr⟩ := h
      have hx' : holder? holders.get runs (inputId a) = some (p, r, tr) := by
        simp only [holderOf?] at hx
        split at hx
        · cases hx
        · exact hx
      have hmem := holder?_mem hx'
      rw [hh] at hmem
      obtain ⟨⟨g, md, hb⟩, hf⟩ := cfgProcsByLabel_mem q _ p hmem
      simp [CFGLinks.unitOf, CFGLinks.bodyOf?, hf, hb, CFGSourceReplay.prepare]
  | _ => rfl

end CFGSymExecLink

/-! ## Splitting the carriers at symbolic execution -/

/-- Carriers whose two components are those of the records `rs` are the records' carriers. -/
private theorem links_eq_of_maps :
    ∀ (links : List (RuntimeBackLink × CFGCarriers)) (rs : List PhaseRecord),
      links.map (·.1) = rs.map PhaseRecord.link →
      links.map (·.2) = rs.map PhaseRecord.cfgCarriers →
      links = rs.map fun r => (r.link, r.cfgCarriers)
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | l :: ls, r :: rs, h1, h2 => by
    simp only [List.map_cons, List.cons.injEq] at h1 h2 ⊢
    exact ⟨Prod.ext h1.1 h2.1, links_eq_of_maps ls rs h1.2 h2.2⟩

/-- **The carriers split at the first cross carrier.** For carriers whose components are those
    of the records `pre ++ s :: post` (`PhaseRecord.link`, `PhaseRecord.cfgCarriers`), where no
    record of `pre` has a cross carrier and `s` has the cross carrier `x`, `splitAtCross` gives
    the CFG back-links of `pre`, `x`, and the statement back-links of `post`. -/
theorem splitAtCross_records (pre post : List PhaseRecord) (s : PhaseRecord) (x : CFGCross)
    (links : List (RuntimeBackLink × CFGCarriers))
    (h1 : links.map (·.1) = (pre ++ s :: post).map PhaseRecord.link)
    (h2 : links.map (·.2) = (pre ++ s :: post).map PhaseRecord.cfgCarriers)
    (hpre : ∀ r ∈ pre, r.cfgCarriers.cross = none) (hs : s.cfgCarriers.cross = some x) :
    splitAtCross links = some (pre.map (·.cfgCarriers.link), x, post.map PhaseRecord.link) := by
  rw [links_eq_of_maps links _ h1 h2]
  clear h1 h2
  induction pre with
  | nil => simp [splitAtCross, hs]
  | cons r pre ih =>
    simp only [List.cons_append, List.map_cons, splitAtCross,
      hpre r List.mem_cons_self]
    rw [ih fun r' hr' => hpre r' (List.mem_cons_of_mem _ hr')]
    rfl

/-- The names of the phases after symbolic execution, whose CFG back-link under `--vcgen
    symexec` is unavailable (`symExecCFGLinkOf`). -/
def symExecAfterNames : List String :=
  [(symExecPipelinePhase).phase.name, betaReducePipelinePhase.phase.name,
    contextualRewritePhase.phase.name, (lambdaLiftPipelinePhase).phase.name,
    separateVarNamesPipelinePhase.phase.name, stringsToSmtPipelinePhase.phase.name]

/-- The CFG back-link of a phase not named as one after symbolic execution is one of a phase
    before it (`CFGLinks.AboveSymExec`). -/
private theorem symExecCFGLinkOf_above {name : String} (h : symExecAfterNames.contains name = false)
    (input output : Program) :
    CFGLinks.AboveSymExec (symExecCFGLinkOf name input output) input output := by
  unfold symExecCFGLinkOf
  simp only [symExecAfterNames] at h
  simp only [h, Bool.false_eq_true, ite_false]
  by_cases hu : [(filterProceduresPipelinePhase []).phase.name,
      loopElimPipelinePhase.phase.name, insertLoopInvariantAssertsPipelinePhase.phase.name,
      NondetElim.nondetElimPipelinePhase.phase.name,
      termCheckPipelinePhase.phase.name].contains name = true
  · simp only [hu, ite_true]
    exact ⟨name, Or.inr (Or.inl rfl)⟩
  · simp only [hu, Bool.false_eq_true, ite_false]
    by_cases hp : (name == (precondElimPipelinePhase).phase.name) = true
    · simp only [hp, ite_true]
      exact ⟨name, Or.inr (Or.inr (Or.inl rfl))⟩
    · simp only [hp, Bool.false_eq_true, ite_false]
      by_cases hl : (name == cfgLoopElimPipelinePhase.phase.name) = true
      · simp only [hl, ite_true]
        exact ⟨name, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · simp only [hl, Bool.false_eq_true, ite_false]
        by_cases hc : (name == callElimPipelinePhase.phase.name) = true
        · simp only [hc, ite_true]
          exact ⟨name, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
        · simp only [hc, Bool.false_eq_true, ite_false]
          exact ⟨name, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨_, fun _ hF => cfgReplayFactory_ok _ hF, rfl⟩))))⟩

/-- The phases of `coreStatementLinkedPhases` under `--vcgen symexec` before symbolic
    execution have no cross carrier, and none is named as a phase after it. -/
private theorem beforeSymExec_facts (options : VerifyOptions) (m : MergeMode)
    (hv : options.vcgen = .symexec m) :
    ∀ q ∈ transformLinkedPhases options ++
      preSymbolicEvalPipelinePhases.map (fun phase =>
          if phase.phase.name == NondetElim.nondetElimPipelinePhase.phase.name then
            nondetElimCexLink phase
          else if phase.phase.name == genOpaqueTypeParamsPipelinePhase.phase.name then
            segmentTopCexLink phase
          else if phase.phase.name == monomorphizeFunctionsPipelinePhase.phase.name then
            segmentInnerCexLink phase
          else if phase.phase.name == simplifyPhase.phase.name then segmentInnerCexLink phase
          else withDirectCexLink phase),
      q.buildCrossLink = none ∧ symExecAfterNames.contains q.phase.name = false := by
  intro q hq
  rcases hp : options.proceduresToVerify with _ | ps <;>
    simp only [transformLinkedPhases, hv, ↓reduceIte, procedureFilterPhases, hp, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append, List.append_nil,
      NondetElim.nondetElimPipelinePhase, modelPreservingPipelinePhase, beq_iff_eq,
      genOpaqueTypeParamsPipelinePhase, monomorphizeFunctionsPipelinePhase, simplifyPhase,
      preSymbolicEvalPipelinePhases, String.reduceEq, List.mem_cons, List.not_mem_nil,
      or_false] at hq
  all_goals
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    all_goals exact ⟨rfl, by first | decide | rfl⟩

/-- **Under `--vcgen symexec` the carriers split at symbolic execution.** The records of a run
    of `coreLinkedPhases options moreFns` with carriers `links` are `pre ++ s :: post`, with `s`
    symbolic execution's record, and `splitAtCross links` gives the CFG back-links of `pre`, the
    cross carrier of `s` and the statement back-links of `post`. Each record of `pre` has the CFG
    back-link of a phase before symbolic execution (`CFGLinks.AboveSymExec`), and the cross
    carrier's link is `CFGSymExecLink.crossLink` with the holders of `s`'s input. -/
theorem coreLinkedPhases_symExec_split (options : VerifyOptions)
    (moreFns : @Lambda.Factory CoreLParams) (m : MergeMode)
    (hv : options.vcgen = .symexec m)
    (links : List (RuntimeBackLink × CFGCarriers)) (records : List PhaseRecord)
    (h1 : links.map (·.1) = records.map PhaseRecord.link)
    (h2 : links.map (·.2) = records.map PhaseRecord.cfgCarriers)
    (hmap : records.map (·.phase) = coreLinkedPhases options moreFns) :
    ∃ pre s post x, records = pre ++ s :: post ∧
      splitAtCross links = some (pre.map (·.cfgCarriers.link), x, post.map PhaseRecord.link) ∧
      (∀ r ∈ pre, CFGLinks.AboveSymExec r.cfgCarriers.link r.input r.output) ∧
      ∃ name inputId holders runs, holders.get.cfgByLabel = CFGSymExecLink.cfgProcsByLabel s.input ∧
        x.link = CFGSymExecLink.crossLink name inputId holders runs := by
  have hdec : coreLinkedPhases options moreFns =
      (transformLinkedPhases options ++
        preSymbolicEvalPipelinePhases.map (fun phase =>
          if phase.phase.name == NondetElim.nondetElimPipelinePhase.phase.name then
            nondetElimCexLink phase
          else if phase.phase.name == genOpaqueTypeParamsPipelinePhase.phase.name then
            segmentTopCexLink phase
          else if phase.phase.name == monomorphizeFunctionsPipelinePhase.phase.name then
            segmentInnerCexLink phase
          else if phase.phase.name == simplifyPhase.phase.name then segmentInnerCexLink phase
          else withDirectCexLink phase)).map withSymExecCFGLink ++
        withSymExecCFGLink (symExecCexLink options moreFns) ::
          ([headOnlyCexLink betaReducePipelinePhase, headOnlyCexLink contextualRewritePhase,
            headOnlyCexLink (lambdaLiftPipelinePhase moreFns),
            unchangedLabelCexLink separateVarNamesPipelinePhase,
            stringsToSmtCexLink stringsToSmtPipelinePhase].map withSymExecCFGLink) := by
    simp [coreLinkedPhases, coreStatementLinkedPhases, hv]
  have hfacts := beforeSymExec_facts options m hv
  rw [hdec] at hmap
  obtain ⟨pre, rest, rfl, hpre, hrest⟩ := List.map_eq_append_iff.1 hmap
  obtain ⟨s, post, rfl, hs, -⟩ := List.map_eq_cons_iff.1 hrest
  have hpre' : ∀ r ∈ pre, ∃ q, r.phase = withSymExecCFGLink q ∧ q.buildCrossLink = none ∧
      symExecAfterNames.contains q.phase.name = false := by
    intro r hr
    have hmem : r.phase ∈ pre.map (·.phase) := List.mem_map_of_mem hr
    rw [hpre] at hmem
    obtain ⟨q, hq, hqr⟩ := List.mem_map.1 hmem
    exact ⟨q, hqr.symm, hfacts q hq⟩
  obtain ⟨x, hsx, name, inputId, holders, runs, hhol, hxl⟩ : ∃ x, s.cfgCarriers.cross = some x ∧
      ∃ name inputId holders runs,
        holders.get.cfgByLabel = CFGSymExecLink.cfgProcsByLabel s.input ∧
        x.link = CFGSymExecLink.crossLink name inputId holders runs := by
    simp only [PhaseRecord.cfgCarriers, PipelinePhase.cfgCarriers, hs, withSymExecCFGLink,
      symExecCexLink, Option.map_some]
    exact ⟨_, rfl, _, _, _, _, rfl, rfl⟩
  refine ⟨pre, s, post, x, rfl, splitAtCross_records pre post s x links h1 h2 ?_ hsx, ?_,
    name, inputId, holders, runs, hhol, hxl⟩
  · intro r hr
    obtain ⟨q, hq, hc, -⟩ := hpre' r hr
    simp [PhaseRecord.cfgCarriers, PipelinePhase.cfgCarriers, hq, withSymExecCFGLink, hc]
  · intro r hr
    obtain ⟨q, hq, -, hn⟩ := hpre' r hr
    simp only [PhaseRecord.cfgCarriers, PipelinePhase.cfgCarriers, hq, withSymExecCFGLink]
    exact symExecCFGLinkOf_above hn _ _

/-! ## The lift across -/

/-- **The cross from one rerun is the cross carrier's.** The CFG outcome `CFGCross.crossAt`
    computes from the statement outcome `o` and the rerun of the run at its head
    (`CFGCross.rerunOf`, `CFGCross.runAt`) is the cross carrier's lift of `o`
    (`CexLift.composeCross`). -/
theorem CFGCross.crossAt_eq (x : CFGCross) (isCover : Bool) (π : String → Option Procedure)
    (g : DetCFG) (tC : CFGSourceReplay.CFGTarget) (n : Option String)
    (o : BackLinkOutcome Expression Command) :
    CFGCross.crossAt o (x.rerunOf π g tC (x.runAt isCover tC o)) =
      CexLift.composeCross g o ((x.link isCover).build tC n π) := by
  by_cases he : o = ⟨[], none⟩
  · subst he
    rfl
  have h1 : ∀ r, CFGCross.crossAt o r = (r.map (·.1)).getD .empty := by
    intro r
    unfold CFGCross.crossAt
    split
    · exact absurd rfl he
    · rfl
  have h2 : CexLift.composeCross g o ((x.link isCover).build tC n π) =
      ((x.link isCover).build tC n π).lift g o := by
    unfold CexLift.composeCross
    split
    · exact absurd rfl he
    · rfl
  rw [h1, h2, x.lift_eq]
  unfold CFGCross.runAt
  generalize (o.chain.head?.map (·.cfg.getEnv)).bind
    (fun env => (x.modelRun isCover tC env).map (env, ·)) = run
  rcases run with _ | ⟨env, _ | r⟩ <;> rfl

/-- `procNameNotUnique?` gives no reason for `n` only when at most one procedure has that
    name. -/
private theorem procNameNotUnique?_eq_none {p : Program} {n : String}
    (h : procNameNotUnique? p (some n) = none) :
    (p.decls.filter (Decl.isProcNamed n)).length ≤ 1 := by
  simp only [procNameNotUnique?] at h
  split at h
  · cases h
  · omega

/-- **What a CFG outcome of `liftAcross?` is.** If `VCResult.liftAcross?` reconstructs the CFG
    outcome `o`, the result it lifts is pending with reconstruction inputs, the carriers split at
    a cross carrier (`splitAtCross`), and `o` is empty (a lift not run) or, when at most one
    procedure has the name of the procedure the extraction link starts in, the extracted
    outcome (`extractedOutcome`) lifted across the split carriers
    (`CexLift.composeAcrossRuntime`). -/
theorem VCResult.liftAcross?_reconstructedCFG {result r : VCResult}
    {factory : @Lambda.Factory CoreLParams} {π : String → Option Procedure}
    {links : List (RuntimeBackLink × CFGCarriers)} {oblProgram : Program}
    {facts : Std.HashSet String} {hasContracts : Bool}
    {o : Imperative.CFGLift.BackLinkOutcome Expression Command}
    (h : result.liftAcross? factory π links oblProgram facts hasContracts = some r)
    (ho : r.reconstruction = .reconstructedCFG o) :
    ∃ valuation verdict extractionLink lob upper x lower,
      result.reconstruction = .pending (some (valuation, verdict, extractionLink, lob)) ∧
      splitAtCross links = some (upper, x, lower) ∧
      (o = .empty ∨
        (∀ n, oblProgram.procNameOfBody? extractionLink.entryStatements = some n →
          (oblProgram.decls.filter (Decl.isProcNamed n)).length ≤ 1) ∧
        o = CexLift.composeAcrossRuntime π result.target
          (oblProgram.procNameOfBody? extractionLink.entryStatements) lower
          (x.link (result.obligation.property == .cover)) upper
          (extractedOutcome factory π valuation verdict extractionLink lob).2) := by
  unfold VCResult.liftAcross? at h
  split at h
  next valuation verdict extractionLink lob hpend =>
    simp only [bind, Option.bind, guard] at h
    split at h <;> try cases h
    split at h <;> try cases h
    rename_i sp hsp
    obtain ⟨upper, x, lower⟩ := sp
    simp only at h
    split at h <;> try cases h
    refine ⟨valuation, verdict, extractionLink, lob, upper, x, lower, hpend, hsp, ?_⟩
    split at h
    · left
      simp only [pure, Option.some.injEq] at h
      subst h
      simp only [VCResult.notLiftedCFG, Reconstruction.reconstructedCFG.injEq] at ho
      exact ho.symm
    rename_i hnu
    have hnu' : ∀ n, oblProgram.procNameOfBody? extractionLink.entryStatements = some n →
        (oblProgram.decls.filter (Decl.isProcNamed n)).length ≤ 1 := by
      intro n hn
      apply procNameNotUnique?_eq_none
      rw [← hn]
      cases hq : procNameNotUnique? oblProgram
        (oblProgram.procNameOfBody? extractionLink.entryStatements) with
      | none => rfl
      | some w => exact absurd hq (hnu w)
    suffices o = .empty ∨ o = CexLift.composeAcrossRuntime π result.target
        (oblProgram.procNameOfBody? extractionLink.entryStatements) lower
        (x.link (result.obligation.property == .cover)) upper
        (extractedOutcome factory π valuation verdict extractionLink lob).2 by
      rcases this with ho | ho
      · exact .inl ho
      · exact .inr ⟨hnu', ho⟩
    repeat' (first | (injection h with h; subst h) | (subst h) | (cases h; done) |
      (simp only [pure] at h) | split at h)
    all_goals first
      | (left
         simp only [VCResult.overWorkBudgetCFG, VCResult.notLiftedCFG,
           Reconstruction.reconstructedCFG.injEq] at ho
         exact ho.symm)
      | (right
         simp only [Reconstruction.reconstructedCFG.injEq] at ho
         rw [← ho]
         simp only [composeCFGLinksNoLink_fst, composeRuntimeBackLinksNoLink_fst,
           CexLift.composeAcrossRuntime, VCResult.target]
         rw [← CFGCross.crossAt_eq]
         try rfl)
  next => cases h

/-! ## End to end -/

/-- **End-to-end soundness of a lifted CFG counterexample.** Under `--vcgen symexec`, take a
    recording run of `coreLinkedPhases options moreFns` on `p` with output `pk` and carriers
    `links`, and a verifier result that meets `LiftPremises` for that run, as for
    `verify_counterexample_sound_pipeline` (with unique procedure names in `p` when only some
    procedures are verified). Let `n` be the procedure of `pk` the obligation's link starts in.
    Every CFG outcome that `VCResult.liftAcross?` reconstructs is valid (`CFGLift.ValidOutcomeOf`
    for `CFGTarget.validity π`) for the target as the pipeline rewrites it, at the bracketed CFG
    in `p` (`CFGLinks.unitOf`) of the procedure the lift names at the top. The verifier runs
    these phases on the program type checking returns, so `p` is that program. Trusted, not
    proved: the hoisting before type checking keeps the meaning of each nondeterministic `goto`,
    so a failing run of `p` is a failing run of the program as written.
    `pk` is contract-free because the linked extraction accepts it
    (`extractLinkedObligations_contractFree`). The lift is not run when more than one procedure
    of `pk` is named `n`. Proof idea: split the carriers at symbolic execution and compose the
    validity of the three parts. -/
theorem verify_counterexample_sound_cfg
    (p : Program) (options : VerifyOptions) (moreFns : @Lambda.Factory CoreLParams)
    (m : MergeMode) (hv : options.vcgen = .symexec m)
    (pk : Program) (links : List (RuntimeBackLink × CFGCarriers))
    (huniq : options.proceduresToVerify.isSome → p.ProcNamesUnique)
    (factory : @Lambda.Factory CoreLParams) (π : String → Option Procedure)
    (result : VCResult) (valuation : RStore Expression)
    (link : ObligationExtraction.ExtractBackLink)
    (hrun : ∃ s0 ctx pfx k lr ri ru w st ins dr lr' w', runTransformsRecording true p
      (coreLinkedPhases options moreFns) s0 ctx pfx k lr ri ru w =
        .ok (pk, st, links, ins, dr, lr') w')
    (h : LiftPremises p (coreLinkedPhases options moreFns) pk (links.map (·.1)) factory result
      valuation link) :
    ∃ n, pk.procNameOfBody? link.entryStatements = some n ∧
      ∀ facts hasContracts r o,
        result.liftAcross? factory π links pk facts hasContracts = some r →
        r.reconstruction = .reconstructedCFG o →
        ∃ upper x lower, splitAtCross links = some (upper, x, lower) ∧
          let xl := x.link (result.obligation.property == .cover)
          let st := runtimeState result.target (some n) lower
          let top := CexLift.runtimeState (xl.upstreamTarget st.1 st.2) (xl.rename st.1 st.2)
            upper
          CFGLift.ValidOutcomeOf (CFGTarget.validity π) top.1 (CFGLinks.unitOf p top.2) o := by
  obtain ⟨s0, ctx, pfx, k, lr, ri, ru, w, st, ins, dr, lr', w', hrun⟩ := hrun
  obtain ⟨records, hrec, hcfg, hmap⟩ :=
    runTransformsRecording_records_cfg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun
  obtain ⟨-, hWF, hCB, ⟨verdict0, lob, hpend⟩, ⟨arr, hext, hmem, hrm⟩, hmb, hsc⟩ := h
  have hl : result.liftObligation = lob := by simp [VCResult.liftObligation, hpend]
  rw [hl] at hmem hrm hmb hsc
  obtain ⟨hlab, -, -, hmd, -⟩ := hrm
  obtain ⟨n, hn, hvalid⟩ :=
    reconstructAssertionFromCexValuation_valid_bodyOf_of_cex factory pk arr hext lob link hmem π
      replayFuelGuess hWF hCB _
      (cexValuationValid_of_lift factory lob valuation verdict0 vcCheckDefaultFuel)
      (fun _ _ => hmb) (fun _ e o _ => hsc e o)
  have hcf := ObligationExtraction.extractLinkedObligations_contractFree hext
  refine ⟨n, hn, fun facts hasContracts r o hr ho => ?_⟩
  obtain ⟨valuation', verdict, extractionLink, lob', upper, x, lower, hpend', hsplit, hor⟩ :=
    VCResult.liftAcross?_reconstructedCFG hr ho
  rw [hpend] at hpend'
  simp only [Reconstruction.pending.injEq, Option.some.injEq, Prod.mk.injEq] at hpend'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hpend'
  obtain ⟨pre, s, post, x', rfl, hsplit', hpre, name, inputId, holders, runs, hholders, hx⟩ :=
    coreLinkedPhases_symExec_split options moreFns m hv links records hrec.1 hcfg hmap
  rw [hsplit] at hsplit'
  simp only [Option.some.injEq, Prod.mk.injEq] at hsplit'
  obtain ⟨rfl, rfl, rfl⟩ := hsplit'
  refine ⟨_, _, _, hsplit, ?_⟩
  -- A lift over the work budget gives the empty outcome, which is valid.
  rcases hor with rfl | ⟨huniqn, rfl⟩
  · intro _ _ _
    exact CexLift.valid_empty _ _
  have huniqn := huniqn n hn
  generalize (result.obligation.property == .cover) = k
  -- The producer: the extracted outcome is valid at the obligation procedure's unit.
  have hprod : ValidOutcomeOf (genuineFeasibleT π) result.target (pk.unitBodyOf n)
      (extractedOutcome factory π valuation verdict0 link lob).2 := by
    simp only [extractedOutcome]
    rw [VCResult.target, hlab, hmd]
    exact Program.unitBodyOf_of_contractFree hcf n ▸ (hvalid huniqn).2
  -- The lower levels: a suffix of the statement levels of the whole run.
  have hall := coreLinkedPhases_levelsOKT π p options moreFns pk _ _ hrec hmap huniq
    (pk.unitBodyOf n) result.target (some n)
  have hlower : LevelsOKT π (pk.unitBodyOf n) result.target (some n)
      (post.map PhaseRecord.link) := by
    have hlevels := hall
    rw [hrec.1, List.map_append, List.map_cons] at hlevels
    exact (CexLift.levelsOKT_append_right _ _ hlevels).2
  -- The upper levels, from the unit the cross carrier lifts at.
  obtain ⟨hch, hhead, -, -⟩ := hrec.2
  have hlast := PhaseRecord.Chained.last_output pre s post hch
  have hupper := CFGLinks.cfgLevelsOKT_above π
    ((x.link k).upstreamTarget (runtimeState result.target (some n) (post.map PhaseRecord.link)).1
      (runtimeState result.target (some n) (post.map PhaseRecord.link)).2)
    ((x.link k).rename (runtimeState result.target (some n) (post.map PhaseRecord.link)).1
      (runtimeState result.target (some n) (post.map PhaseRecord.link)).2)
    s.input pre (PhaseRecord.Chained.append_left _ _ hch) hpre hlast
  have hsu := hx ▸ CFGSymExecLink.crossLink_sourceUnit name inputId s.input holders hholders runs k
    (runtimeState result.target (some n) (post.map PhaseRecord.link)).1
    (runtimeState result.target (some n) (post.map PhaseRecord.link)).2
  rw [← hsu] at hupper
  obtain ⟨hupper, htop⟩ := hupper
  have hp : (pre.head?.map (·.input)).getD s.input = p := by
    cases pre with
    | nil => exact hhead s rfl
    | cons r _ => exact hhead r rfl
  rw [hp] at htop
  have hsound := CexLift.composeAcrossRuntime_sound π result.target (some n) (pk.unitBodyOf n)
    (post.map PhaseRecord.link) (x.link k) (pre.map (·.cfgCarriers.link)) hlower
    (hx ▸ CFGSymExecLink.crossLink_preserves name inputId holders runs k π _ _ _ _) hupper
    _ hprod
  rw [htop] at hsound
  rw [hn]
  exact hsound

/-- **A claim of a valid CFG outcome is valid, and a run of the reference semantics.** If `o`
    is valid at `g` for `t` (`CFGLift.ValidOutcomeOf`, as `verify_counterexample_sound_cfg`
    concludes), its claim `(c, f)` is valid for `t` (`CFGTarget.Valid π`), starts with an empty
    store (`startEnv`) and, when `o` has no slices, starts at the top of `g` (`isTopLevelAt`).
    Under the premises of `CFGSourceReplay.core_cfgReplaySound`, the claim is a call-aware CFG
    reference run from its start. For an assertion or cover target `a` (a cover when `k`), the
    claim's events are those of such a run (`Calls.CFGInterrupted`), every assumption among them
    holds (`Calls.PathFeasible`), and one of them fails `a` as a check of its kind
    (`CFGSourceReplay.failureOfKind`): for an assertion, an assertion with `a`'s id evaluates to
    false; for a cover, the run reaches a cover with `a`'s id with its condition true. For a
    point, loop-entry or loop-maintenance target, such a run reaches the check on a feasible
    path with its expression or the loop's invariant false (`CFGTarget.Reached`). The claim's
    factory is the one its reruns used: at a phase whose link extends the factory below it
    (`cfgReplayFactory`), that factory keeps its definition for a name it has and gains the
    input's functions only for names it lacks; the theorem does not relate it to the
    type-checked program's functions. -/
theorem verify_counterexample_sound_cfg_claim
    {t : CFGTarget} {g : DetCFG} {π : String → Option Procedure}
    {o : Imperative.CFGLift.BackLinkOutcome Expression Command}
    (hv : CFGLift.ValidOutcomeOf (CFGTarget.validity π) t g o) {c : CFGLift.CFGCex} {f : Nat}
    (hc : o.claim = some (c, f)) :
    t.Valid π f c ∧ (∃ Fr, c.cfg.env = CFGSourceReplay.startEnv Fr) ∧
      (o.slices = [] → Imperative.CFGLift.isTopLevelAt g c) ∧
      (∀ a k, t = .assert a k → Calls.ProcsOk π →
        ∀ (F : Expression.Factory), EvalFactoryWF F.factory → FactoryWF (P := Expression) F →
          c.cfg.Denoting F → Calls.CFGCfgInv π F (c.cfg.abs F) →
          ∃ revs : List (IEvent Expression),
            Calls.CFGInterrupted π (c.cfg.abs F) (revs.map (REvent.abs F)) ∧
            (∃ ev ∈ revs, CFGSourceReplay.failureOfKind k a f ev = true) ∧
            Calls.PathFeasible f revs) ∧
      ((∀ a k, t ≠ .assert a k) → Calls.ProcsOk π →
        ∀ (F : Expression.Factory), EvalFactoryWF F.factory → FactoryWF (P := Expression) F →
          c.cfg.Denoting F → Calls.CFGCfgInv π F (c.cfg.abs F) → t.Reached π F f c.cfg) := by
  obtain ⟨htop, hclaim, -⟩ := hv
  obtain ⟨hvc, hstart⟩ := (hclaim c f hc).1
  refine ⟨hvc, hstart, fun hs => htop c (by simp [CexLift.Outcome.chain, hs, hc]), ?_, ?_⟩
  · intro a k ht hprocs F hEvalF hfac hd hinv
    subst ht
    exact CFGSourceReplay.core_cfgReplaySound π a k f c hprocs F hEvalF hfac hd hinv hvc
  · intro hwalk hprocs F hEvalF hfac hd hinv
    exact CFGSourceReplay.CFGTarget.reached_of_valid hvc hwalk hprocs F hEvalF hfac hd hinv

/-- **A reported CFG claim at a procedure without calls is a run of the reference semantics.**
    Take a claim `(c, f)` of an outcome `o` valid at `g` for `t`, as
    `verify_counterexample_sound_cfg` concludes, with no slices (as for a `Fail` outcome,
    `Outcome.isFail`), at a CFG `g` without calls (`DetCFG.callFree`). The claim starts at the
    entry block of `g` with an empty store. For an assertion or cover target `a` (a cover when
    `k`), under `Calls.ProcsOk`
    and the factory premises of `CFGSourceReplay.core_cfgReplaySound`, at a factory `F` whose
    runtime factory is the claim's, the claim's events are those of a call-aware CFG reference
    run from its start (`Calls.CFGInterrupted`), every assumption among them holds
    (`Calls.PathFeasible`), and one of them fails `a` as a check of its kind
    (`CFGSourceReplay.failureOfKind`; for a cover: reaches a cover with `a`'s id with its
    condition true). For a point, loop-entry or loop-maintenance target, such a run reaches the
    check on a feasible path with its expression or the loop's invariant false
    (`CFGTarget.Reached`). -/
theorem verify_counterexample_sound_cfg_claim_callFree
    {t : CFGTarget} {g : DetCFG} {π : String → Option Procedure}
    {o : Imperative.CFGLift.BackLinkOutcome Expression Command}
    (hv : CFGLift.ValidOutcomeOf (CFGTarget.validity π) t g o) {c : CFGLift.CFGCex} {f : Nat}
    (hc : o.claim = some (c, f)) (hs : o.slices = []) (hg : g.callFree = true)
    (hprocs : Calls.ProcsOk π) (F : Expression.Factory) (hEvalF : EvalFactoryWF F.factory)
    (hfac : FactoryWF (P := Expression) F) (hFr : c.cfg.env.factory = F.factory) :
    c.cfg = .atBlock g g.entry (CFGSourceReplay.startEnv F.factory) ∧
      (∀ a k, t = .assert a k →
        ∃ revs : List (IEvent Expression),
          Calls.CFGInterrupted π (c.cfg.abs F) (revs.map (REvent.abs F)) ∧
          (∃ ev ∈ revs, CFGSourceReplay.failureOfKind k a f ev = true) ∧
          Calls.PathFeasible f revs) ∧
      ((∀ a k, t ≠ .assert a k) → t.Reached π F f c.cfg) := by
  obtain ⟨-, ⟨Fr, henv⟩, htop, hsound, hwalk⟩ := verify_counterexample_sound_cfg_claim hv hc
  obtain ⟨ρ, hρ⟩ := htop hs
  have hstart : c.cfg = .atBlock g g.entry (CFGSourceReplay.startEnv F.factory) := by
    rw [hρ] at henv hFr ⊢
    simp only [ICFGConfig.env] at henv hFr
    subst henv
    have : Fr = F.factory := by simpa [CFGSourceReplay.startEnv] using hFr
    rw [this]
  obtain ⟨hd, hinv⟩ := CFGSourceReplay.start_callFree (π := π) hstart hg rfl
  exact ⟨hstart, fun a k ht => hsound a k ht hprocs F hEvalF hfac hd hinv,
    fun hw => hwalk hw hprocs F hEvalF hfac hd hinv⟩

/-- **A check no CFG procedure holds takes the statement lift**: when `VCResult.liftAcross?`
    gives no result, `VCResult.liftWithCarriers` is `VCResult.liftCounterexampleChecked`
    through the run's statement carriers. -/
theorem VCResult.liftWithCarriers_of_none (result : VCResult)
    (factory : @Lambda.Factory CoreLParams) (π : String → Option Procedure)
    (links : List (RuntimeBackLink × CFGCarriers)) (oblProgram : Program)
    (facts : Std.HashSet String) (lemmas : LemmaCheck) (hasContracts : Bool)
    (h : result.liftAcross? factory π links oblProgram facts hasContracts = none) :
    result.liftWithCarriers factory π links oblProgram facts lemmas hasContracts =
      result.liftCounterexampleChecked factory π (links.map (·.1)) oblProgram facts lemmas
        hasContracts := by
  simp [VCResult.liftWithCarriers, h]

/-- The checked statement lift reconstructs the empty outcome or the outcome of the unchecked
    one (`VCResult.liftCounterexample`): the checks change only its verdict and reasons. -/
private theorem VCResult.liftCounterexampleChecked_reconstruction (result : VCResult)
    (factory : @Lambda.Factory CoreLParams) (π : String → Option Procedure)
    (links : List RuntimeBackLink) (oblProgram : Program) (facts : Std.HashSet String)
    (lemmas : LemmaCheck) (hasContracts : Bool) {o : BackLinkOutcome Expression Command}
    (h : (result.liftCounterexampleChecked factory π links oblProgram facts lemmas
      hasContracts).reconstruction = .reconstructed o) :
    o = .empty ∨
      (result.liftCounterexample factory π links oblProgram).reconstruction = .reconstructed o := by
  unfold VCResult.liftCounterexampleChecked at h
  split at h
  · right
    rw [← liftCounterexample_reconstruction_facts result factory π links oblProgram facts]
    unfold VCResult.liftCheckedWithin at h
    generalize result.liftCounterexample factory π links oblProgram facts = l at h ⊢
    simp only at h
    split at h <;> (try split at h) <;> (try split at h) <;> simp_all
  · left
    simp [VCResult.overWorkBudget] at h
    exact h.symm

/-- **End-to-end soundness of the statement lift of a check no CFG procedure holds.** In the
    situation of `verify_counterexample_sound_pipeline`, for a run whose carriers are `links`
    (statement carriers `links.map (·.1)`), when `VCResult.liftAcross?` gives no result, the
    outcome `VCResult.liftWithCarriers` reconstructs is valid for the target as rewritten along
    the pipeline, at the unit the first level lifts at, when at most one procedure of `pk` has
    the name of the procedure the obligation's link starts in. `pk` is contract-free because the
    linked extraction accepts it (`extractLinkedObligations_contractFree`). -/
theorem verify_counterexample_sound_statement
    (p : Program) (options : VerifyOptions) (moreFns : @Lambda.Factory CoreLParams)
    (pk : Program) (links : List (RuntimeBackLink × CFGCarriers))
    (huniq : options.proceduresToVerify.isSome → p.ProcNamesUnique)
    (factory : @Lambda.Factory CoreLParams) (π : String → Option Procedure)
    (result : VCResult) (valuation : RStore Expression)
    (link : ObligationExtraction.ExtractBackLink)
    (h : LiftPremises p (coreLinkedPhases options moreFns) pk (links.map (·.1)) factory result
      valuation link) :
    ∃ n, pk.procNameOfBody? link.entryStatements = some n ∧
      ((pk.decls.filter (Decl.isProcNamed n)).length ≤ 1 →
        ∀ facts lemmas hasContracts o,
          result.liftAcross? factory π links pk facts hasContracts = none →
          (result.liftWithCarriers factory π links pk facts lemmas hasContracts).reconstruction =
            .reconstructed o →
          ValidOutcomeOf (genuineFeasibleT π)
            (runtimeState result.target (some n) (links.map (·.1))).1
            ((runtimeUnits result.target (some n) (links.map (·.1))).headD (pk.unitBodyOf n))
            o) := by
  obtain ⟨-, n, hn, hv⟩ := verify_counterexample_sound_pipeline p options moreFns pk _ huniq
    factory π result valuation link h
  obtain ⟨-, -, -, -, ⟨arr, hext, -⟩, -, -⟩ := h
  have hcf := ObligationExtraction.extractLinkedObligations_contractFree hext
  refine ⟨n, hn, fun hu facts lemmas hasContracts o hnone ho => ?_⟩
  rw [VCResult.liftWithCarriers_of_none _ _ _ _ _ _ _ _ hnone] at ho
  rcases VCResult.liftCounterexampleChecked_reconstruction _ _ _ _ _ _ _ _ ho with rfl | ho
  · exact validOutcomeT_empty ..
  · exact (hv hu).2 hcf o ho

end -- public section

end Core
