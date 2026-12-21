/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PipelineRunRecords
import all Strata.Languages.Core.PipelinePhase
import Strata.Languages.Core.PipelinePhaseProps
import all Strata.Pipeline.Context
import all Init.System.ST
import all Init.System.IO
import Strata.DL.Imperative.Counterexample.Tactics

open Core.StmtLift

/-! # The records of a pipeline run

Key theorems:

* `runTransformsWithBackLinks_records` — a successful run of the pipeline phases returns
  the carriers of a list of run records (`RunRecords`: one record per executed phase,
  chained from the input program to the returned one, each a successful run of its phase);
* `runTransformsWithBackLinks_records_phases` — those records follow the phase list: one
  record per phase of the list, in order;
* `runTransformsRecording_records` — the same for a recording run, which returns the
  records themselves.
* `RunRecords.of_map` — records of a run of phases that differ from others only in what the
  statement lift does not read are records of a run of those others;
* `RunRecords.phasesProduce` — the records of a run are a run of their phases one after the
  other (`PhasesProduce`). -/

namespace Core

public section

/-- A bound computation that succeeds had a successful first step. -/
private theorem eio_bind_ok_inv {ε α β : Type} {x : EIO ε α} {g : α → EIO ε β}
    {w w' : Void IO.RealWorld} {b : β} (h : (x >>= g) w = .ok b w') :
    ∃ a w1, x w = .ok a w1 ∧ g a w1 = .ok b w' := by
  change EST.bind x g w = _ at h
  unfold EST.bind at h
  split at h <;> first | exact ⟨_, _, ‹_›, h⟩ | cases h

/-- Appending a record whose input is the last record's output keeps a record list chained
    (`PhaseRecord.Chained`: each record's input is the previous record's output). -/
private theorem PhaseRecord.Chained.append_single :
    ∀ (rs : List PhaseRecord) (x : PhaseRecord), PhaseRecord.Chained rs →
      (∀ l ∈ rs.getLast?, l.output = x.input) → PhaseRecord.Chained (rs ++ [x])
  := fun
  | [], _, _, _ => trivial
  | [r], x, _, h => ⟨h r rfl, trivial⟩
  | r :: r' :: rs, x, ⟨hhead, htail⟩, h =>
    ⟨hhead, PhaseRecord.Chained.append_single (r' :: rs) x htail (by simpa using h)⟩

/-- A run of `phases` from `p` that has executed no phase, has reached `p` and recorded no
    carrier, is described (`RunRecords`) by the empty record list. -/
private theorem RunRecords.nil [LiftWorkBudget] (p : Program) (phases : List PipelinePhase) :
    RunRecords p phases p [] [] := ⟨rfl, trivial, nofun, rfl, nofun⟩

/-- Records of a run whose carriers are the records' links under one share
    (`PhaseRecord.link`) are records of that run with the carriers under any other share: only
    the carriers depend on the share. -/
private theorem RunRecords.reshare {p cur : Program} {phases : List PipelinePhase}
    {records : List PhaseRecord} (w w' : LiftWorkBudget)
    (h : @RunRecords w p phases cur (records.map (@PhaseRecord.link w)) records) :
    @RunRecords w' p phases cur (records.map (@PhaseRecord.link w')) records :=
  ⟨rfl, h.2⟩

/-- If `records` describe a run of `phases` from `p` that has reached `cur` with carriers
    `links` (`RunRecords`), and a phase `pp` of `phases` runs successfully on `cur` producing
    `next` (`PipelinePhase.Produces`), then appending the record of that run and its carrier
    describes the run reaching `next`. -/
private theorem RunRecords.snoc [LiftWorkBudget] {p : Program} {phases : List PipelinePhase}
    {cur next : Program}
    {links : List RuntimeBackLink} {records : List PhaseRecord} {pp : PipelinePhase}
    (h : RunRecords p phases cur links records) (hpp : pp ∈ phases)
    (hrun : pp.Produces cur next) :
    RunRecords p phases next (links ++ [PhaseRecord.link ⟨pp, cur, next⟩])
      (records ++ [⟨pp, cur, next⟩]) := by
  obtain ⟨hlinks, hchain, hhead, hlast, hall⟩ := h
  refine ⟨by simp [hlinks, PhaseRecord.link],
    PhaseRecord.Chained.append_single _ _ hchain fun l hl => ?_, ?_, by simp, ?_⟩
  · simp [← hlast, Option.mem_def.1 hl]
  · cases records <;> grind
  · grind

/-- An invariant of a `for` loop in `EIO`, indexed by the processed prefix of the list,
    holds of the loop's result for the whole list when every successful step continues
    and extends it by the processed element. -/
private theorem eio_forIn_prefix {ε α β : Type} (f : α → β → EIO ε (ForInStep β))
    (I : List α → β → Prop) :
    ∀ (l pre : List α), (∀ a ∈ l, ∀ pre b w b' w', I pre b → f a b w = .ok b' w' →
      ∃ v, b' = .yield v ∧ I (pre ++ [a]) v) →
      ∀ b w r w', I pre b → forIn l b f w = .ok r w' → I (pre ++ l) r
  | [], pre, _, b, w, r, w', hb, h => by
    rw [List.forIn_nil] at h
    cases h
    simpa using hb
  | a :: l, pre, hf, b, w, r, w', hb, h => by
    rw [List.forIn_cons] at h
    obtain ⟨b', w1, hstep, h⟩ := eio_bind_ok_inv h
    obtain ⟨v, rfl, hv⟩ := hf a (.head _) pre b w b' w1 hb hstep
    simpa using eio_forIn_prefix f I l (pre ++ [a]) (fun c hc => hf c (.tail _ hc)) v w1 r w' hv h

/-- A successful run of a phase's transform is a run of the phase (`PipelinePhase.Produces`). -/
private theorem PipelinePhase.produces_of_run {pp : PipelinePhase} {p p' : Program}
    {s s' : Transform.CoreTransformState} {c : Bool}
    (h : StateT.run (pp.transform p) s = (.ok (c, p'), s')) : pp.Produces p p' :=
  ⟨s, s', by
    simp only [Transform.runWith, StateT.run, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
      StateT.bind] at h ⊢
    rw [h]; rfl⟩

/-- **The records of a run follow the phase list.**  A successful
    `runTransformsWithBackLinks` run of `phases` on `p`, returning `pk` and the carriers
    `links` (a function of the share they are built under), has records (`RunRecords`: one
    record per executed phase, chained from `p` to `pk`, each a successful run of its phase,
    whose links under each share `v` are `links v`) with exactly one record per phase of
    `phases`, in order. -/
theorem runTransformsWithBackLinks_records_phases (p : Program) (phases : List PipelinePhase)
    (s0 : Transform.CoreTransformState) (ctx : Option Strata.Pipeline.PipelineContext)
    (pfx : Option String) (w w' : Void IO.RealWorld)
    (pk : Program) (st : Transform.CoreTransformState)
    (links : LiftWorkBudget → List RuntimeBackLink)
    (h : runTransformsWithBackLinks p phases s0 ctx pfx w = .ok (pk, st, links) w') :
    ∃ records, (∀ v : LiftWorkBudget, RunRecords p phases pk (links v) records) ∧
      records.map (·.phase) = phases := by
  unfold runTransformsWithBackLinks runTransformsRecording at h
  cases ctx <;> cases pfx <;>
    simp only [Transform.runWith, Nat.toString_eq_repr, ite_true, Program.shareWith_eq,
      ite_self] at h
  all_goals
    obtain ⟨⟨_, _, _, _, _, _⟩, _, h, hpure⟩ := eio_bind_ok_inv h
    cases hpure
  all_goals try
    generalize System.FilePath.parent _ = parent at h
    cases parent <;> simp only at h
    rotate_left
    obtain ⟨_, _, -, h⟩ := eio_bind_ok_inv h
  all_goals
    obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, h, hinit⟩ := eio_bind_ok_inv h
    cases hinit
    letI : LiftWorkBudget := ⟨0⟩
    have := eio_forIn_prefix _ (fun pre b =>
      RunRecords p phases b.1 (b.2.2.1.map PhaseRecord.link) b.2.2.1 ∧
        b.2.2.1.map (·.phase) = pre.map Prod.fst)
      phases.zipIdx [] ?_ _ _ _ _ ⟨.nil _ _, rfl⟩ h
    · exact ⟨_, fun v => this.1.reshare _ v, by simpa using this.2⟩
    intro x hmem pre b w b' w' ⟨hrec, hpre⟩ hstep
    have hmem' := List.fst_mem_of_mem_zipIdx hmem
    split at hstep <;> obtain ⟨⟨_ | ⟨_, _⟩, _⟩, _, hres, hstep⟩ := eio_bind_ok_inv hstep <;>
      injection hres with hres <;>
      (try obtain ⟨_, _, hstep0, hstep⟩ := eio_bind_ok_inv hstep) <;>
      (try obtain ⟨_, _, -, hstep⟩ := eio_bind_ok_inv hstep) <;> cases hstep
    all_goals first
      | exact ⟨_, rfl, by
          rw [List.map_append]; exact hrec.snoc hmem' (PipelinePhase.produces_of_run hres),
          by simp [hpre]⟩
      | cases hstep0

/-- A successful `runTransformsWithBackLinks` run of `phases` on `p`, for any telemetry
    context and file prefix, returns one carrier per executed phase under each share `v`: those
    of a chained list of records from `p` to the returned program, each a successful run of one
    of `phases` (`RunRecords`). -/
theorem runTransformsWithBackLinks_records (p : Program) (phases : List PipelinePhase)
    (s0 : Transform.CoreTransformState) (ctx : Option Strata.Pipeline.PipelineContext)
    (pfx : Option String) (w w' : Void IO.RealWorld)
    (pk : Program) (st : Transform.CoreTransformState)
    (links : LiftWorkBudget → List RuntimeBackLink)
    (h : runTransformsWithBackLinks p phases s0 ctx pfx w = .ok (pk, st, links) w') :
    ∃ records, ∀ v : LiftWorkBudget, RunRecords p phases pk (links v) records :=
  let ⟨records, h, _⟩ := runTransformsWithBackLinks_records_phases p phases s0 ctx pfx w w' pk st
    links h
  ⟨records, h⟩

/-- **The records of a recording run.**  A successful `runTransformsRecording true` run of
    `phases` on `p`, returning `pk` and the records `records`, describes the run under each
    share (`RunRecords`, for the carriers of the records under that share), with one record per
    phase of `phases`, in order. -/
theorem runTransformsRecording_records (p : Program) (phases : List PipelinePhase)
    (s0 : Transform.CoreTransformState) (ctx : Option Strata.Pipeline.PipelineContext)
    (pfx : Option String) (k : Nat) (lr : Option LemmaRecord) (ri ru : Bool)
    (w w' : Void IO.RealWorld)
    (pk : Program) (st : Transform.CoreTransformState)
    (records : List PhaseRecord) (ins : List (Nat × Program))
    (dr : List (Imperative.AssertId Expression)) (lr' : Option LemmaRecord)
    (h : runTransformsRecording true p phases s0 ctx pfx k lr ri ru w =
      .ok (pk, st, records, ins, dr, lr') w') :
    (∀ [LiftWorkBudget], RunRecords p phases pk (records.map PhaseRecord.link) records) ∧
      records.map (·.phase) = phases := by
  unfold runTransformsRecording at h
  cases ctx <;> cases pfx <;>
    simp only [Transform.runWith, Nat.toString_eq_repr, ite_true, Program.shareWith_eq,
      ite_self] at h
  all_goals try
    generalize System.FilePath.parent _ = parent at h
    cases parent <;> simp only at h
    rotate_left
    obtain ⟨_, _, -, h⟩ := eio_bind_ok_inv h
  all_goals
    obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, h, hinit⟩ := eio_bind_ok_inv h
    cases hinit
    letI : LiftWorkBudget := ⟨0⟩
    have := eio_forIn_prefix _ (fun pre b =>
      RunRecords p phases b.1 (b.2.2.1.map PhaseRecord.link) b.2.2.1 ∧
        b.2.2.1.map (·.phase) = pre.map Prod.fst)
      phases.zipIdx [] ?_ _ _ _ _ ⟨.nil _ _, rfl⟩ h
    · exact ⟨fun {v} => this.1.reshare _ v, by simpa using this.2⟩
    intro x hmem pre b w b' w' ⟨hrec, hpre⟩ hstep
    have hmem' := List.fst_mem_of_mem_zipIdx hmem
    split at hstep <;> obtain ⟨⟨_ | ⟨_, _⟩, _⟩, _, hres, hstep⟩ := eio_bind_ok_inv hstep <;>
      injection hres with hres <;>
      (try obtain ⟨_, _, hstep0, hstep⟩ := eio_bind_ok_inv hstep) <;>
      (try obtain ⟨_, _, -, hstep⟩ := eio_bind_ok_inv hstep) <;> cases hstep
    all_goals first
      | exact ⟨_, rfl, by
          rw [List.map_append]; exact hrec.snoc hmem' (PipelinePhase.produces_of_run hres),
          by simp [hpre]⟩
      | cases hstep0

/-! ## Records of phases that differ only in other carriers -/

/-- The records `rs` with their phases replaced, in order, by `qs`, the programs kept. -/
private def PhaseRecord.relabel : List PhaseRecord → List PipelinePhase → List PhaseRecord
  | [], _ => []
  | _ :: _, [] => []
  | r :: rs, q :: qs => ⟨q, r.input, r.output⟩ :: PhaseRecord.relabel rs qs

/-- Relabelling records whose phases are `qs` mapped by `f` gives the phases `qs`. -/
private theorem PhaseRecord.relabel_phase (f : PipelinePhase → PipelinePhase) :
    ∀ (rs : List PhaseRecord) (qs : List PipelinePhase), rs.map (·.phase) = qs.map f →
      (PhaseRecord.relabel rs qs).map (·.phase) = qs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: rs, _ :: qs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [PhaseRecord.relabel, List.map_cons, PhaseRecord.relabel_phase f rs qs h.2]

/-- Relabelling records whose phases are `qs` mapped by `f`, where `f` keeps a phase's
    statement back-link and where it can run metered work, keeps their carriers. -/
private theorem PhaseRecord.relabel_link [LiftWorkBudget] (f : PipelinePhase → PipelinePhase)
    (hl : ∀ q (w : LiftWorkBudget),
      @PipelinePhase.buildBackLink (f q) w = @PipelinePhase.buildBackLink q w)
    (hra : ∀ q, (f q).replaysAt = q.replaysAt) :
    ∀ (rs : List PhaseRecord) (qs : List PipelinePhase), rs.map (·.phase) = qs.map f →
      (PhaseRecord.relabel rs qs).map PhaseRecord.link = rs.map PhaseRecord.link
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | r :: rs, q :: qs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [PhaseRecord.relabel, List.map_cons, PhaseRecord.relabel_link f hl hra rs qs h.2,
      List.cons.injEq, and_true]
    simp only [PhaseRecord.link, PhaseRecord.replaysAt, h.1, hl, hra]

/-- Relabelling records whose phases are `qs` mapped by `f` keeps their outputs. -/
private theorem PhaseRecord.relabel_output (f : PipelinePhase → PipelinePhase) :
    ∀ (rs : List PhaseRecord) (qs : List PipelinePhase), rs.map (·.phase) = qs.map f →
      (PhaseRecord.relabel rs qs).map (·.output) = rs.map (·.output)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: rs, _ :: qs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [PhaseRecord.relabel, List.map_cons, PhaseRecord.relabel_output f rs qs h.2]

/-- Relabelling keeps a record list chained. -/
private theorem PhaseRecord.relabel_chained :
    ∀ (rs : List PhaseRecord) (qs : List PipelinePhase), PhaseRecord.Chained rs →
      PhaseRecord.Chained (PhaseRecord.relabel rs qs)
  | [], _, _ => trivial
  | [_], [], _ => trivial
  | [_], _ :: _, _ => trivial
  | _ :: _ :: _, [], _ => trivial
  | _ :: _ :: _, [_], _ => trivial
  | _ :: r' :: rs, _ :: q' :: qs, ⟨h, hc⟩ =>
    ⟨h, PhaseRecord.relabel_chained (r' :: rs) (q' :: qs) hc⟩

/-- Relabelling keeps the input of the first record. -/
private theorem PhaseRecord.relabel_head (p : Program) :
    ∀ (rs : List PhaseRecord) (qs : List PipelinePhase), (∀ r ∈ rs.head?, r.input = p) →
      ∀ r ∈ (PhaseRecord.relabel rs qs).head?, r.input = p
  | [], _, _ => by simp [PhaseRecord.relabel]
  | _ :: _, [], _ => by simp [PhaseRecord.relabel]
  | r :: _, _ :: _, h => fun _ hr => by
    simp only [PhaseRecord.relabel, List.head?_cons, Option.mem_def, Option.some.injEq] at hr
    subst hr
    exact h r rfl

/-- The records relabelled by `qs` from records whose phases are `qs` mapped by `f`, where a
    run of `f q` is a run of `q`, are runs of phases of `qs`. -/
private theorem PhaseRecord.relabel_mem (f : PipelinePhase → PipelinePhase)
    (hP : ∀ q i o, (f q).Produces i o → q.Produces i o) :
    ∀ (rs : List PhaseRecord) (qs : List PipelinePhase), rs.map (·.phase) = qs.map f →
      (∀ r ∈ rs, r.phase.Produces r.input r.output) →
      ∀ r ∈ PhaseRecord.relabel rs qs, r.phase ∈ qs ∧ r.phase.Produces r.input r.output
  | [], _, _, _ => by simp [PhaseRecord.relabel]
  | _ :: _, [], _, _ => by simp [PhaseRecord.relabel]
  | r :: rs, q :: qs, h, hp => by
    simp only [List.map_cons, List.cons.injEq] at h
    intro r' hr'
    simp only [PhaseRecord.relabel, List.mem_cons] at hr'
    rcases hr' with rfl | hr'
    · refine ⟨List.mem_cons.2 (Or.inl rfl), hP _ _ _ ?_⟩
      rw [← h.1]
      exact hp r (List.mem_cons.2 (Or.inl rfl))
    · have := PhaseRecord.relabel_mem f hP rs qs h.2
        (fun x hx => hp x (List.mem_cons.2 (Or.inr hx))) r' hr'
      exact ⟨List.mem_cons.2 (Or.inr this.1), this.2⟩

/-- **Records of phases that differ only in what the lift of statement outcomes does not
    read.** Let `f` keep each phase's statement back-link and where it can run metered work
    (`PipelinePhase.replaysAt`), and let a run of `f q` be a run of
    `q` (as when `f` sets only a phase's carriers for CFG bodies). Records of a run of
    `qs` mapped by `f` (`RunRecords`), one per phase in order, give records of a run of `qs`
    with the same carriers, one per phase in order. -/
theorem RunRecords.of_map [LiftWorkBudget] {f : PipelinePhase → PipelinePhase}
    (hl : ∀ q (w : LiftWorkBudget),
      @PipelinePhase.buildBackLink (f q) w = @PipelinePhase.buildBackLink q w)
    (hra : ∀ q, (f q).replaysAt = q.replaysAt)
    (hP : ∀ q i o, (f q).Produces i o → q.Produces i o)
    {p pk : Program} {qs : List PipelinePhase} {links : List RuntimeBackLink}
    {records : List PhaseRecord}
    (hrec : RunRecords p (qs.map f) pk links records) (hmap : records.map (·.phase) = qs.map f) :
    ∃ records', RunRecords p qs pk links records' ∧ records'.map (·.phase) = qs := by
  obtain ⟨hlinks, hch, hhead, hlast, hall⟩ := hrec
  refine ⟨PhaseRecord.relabel records qs, ⟨?_, PhaseRecord.relabel_chained records qs hch,
    PhaseRecord.relabel_head p records qs hhead, ?_,
    PhaseRecord.relabel_mem f hP records qs hmap fun r hr => (hall r hr).2⟩,
    PhaseRecord.relabel_phase f records qs hmap⟩
  · rw [hlinks, PhaseRecord.relabel_link f hl hra records qs hmap]
  · have hout :=
      congrArg (fun l => l.getLast?.getD p) (PhaseRecord.relabel_output f records qs hmap)
    simp only [List.getLast?_map] at hout
    exact hout.trans hlast

/-- Chained records of successful phase runs from `p` are a run of their phases
    (`PhasesProduce`) from `p` to the last record's output. -/
private theorem PhasesProduce.of_records : ∀ {p : Program} {rs : List PhaseRecord},
    PhaseRecord.Chained rs → (∀ r ∈ rs.head?, r.input = p) →
    (∀ r ∈ rs, r.phase.Produces r.input r.output) →
    PhasesProduce (rs.map (·.phase)) p ((rs.getLast?.map (·.output)).getD p)
  | p, [], _, _, _ => .nil p
  | _, [r], _, hh, hp => by
    obtain rfl := hh r rfl
    exact .cons (hp r List.mem_cons_self) (.nil _)
  | _, r :: r' :: rs, hc, hh, hp => by
    obtain rfl := hh r rfl
    have ih := PhasesProduce.of_records (p := r'.input) hc.2 (fun _ hx => by cases hx; rfl)
      fun x hx => hp x (List.mem_cons_of_mem _ hx)
    refine .cons (hc.1 ▸ hp r List.mem_cons_self) ?_
    rw [List.getLast?_cons_cons]
    cases hx : (r' :: rs).getLast? with
    | none => simp at hx
    | some x => simpa [hx] using ih

/-- **The records of a pipeline run are a run of their phases** (`PhasesProduce`) from the
    input program to the one the run has reached. -/
theorem RunRecords.phasesProduce [LiftWorkBudget] {p cur : Program} {phases : List PipelinePhase}
    {links : List RuntimeBackLink} {records : List PhaseRecord}
    (h : RunRecords p phases cur links records) :
    PhasesProduce (records.map (·.phase)) p cur :=
  h.2.2.2.1 ▸ PhasesProduce.of_records h.2.1 h.2.2.1 fun r hr => (h.2.2.2.2 r hr).2

end -- public section

end Core
