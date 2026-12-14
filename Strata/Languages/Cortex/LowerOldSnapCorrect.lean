/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerOldSnapRun
import all Strata.Languages.Cortex.LowerOld
import all Strata.Languages.Cortex.LowerOldSnapProps
import all Strata.Languages.Cortex.LowerOldSnapSim
import all Strata.Languages.Cortex.LowerOldSnapRun
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.AST
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.TypedRunProps
import Strata.Languages.Cortex.SemanticsProps
import Strata.Languages.Cortex.LangDefProps
import Strata.Util.ExceptProps

/-! # Correctness of `LowerOld.snapshotsPass`

A run of the input from an entry starts with the assumptions of its constraints, the same in the
lowered body, and then runs the body. `runs_snap` simulates it from the related entry
configurations (`CfgR`): equal ones for a body without snapshots, and for a body with snapshots
the same assumptions before the jump to the old entry block or to the new one, which declares the
ghosts and the flags (`SnapCfg`). Its premises at entry (`EntryOK`) come from the initial
environment: it binds the globals and the parameters a body reads and does not declare, no local
a body declares, and no name with the prefix `@` of the ghosts and the flags. A run to a return
ends in states that agree off the ghosts, which the postconditions of the procedure do not read.

## Key definitions

- `snapFrame`, `snapEntryOf`: the lowered frames and entries.
- `SnapPre`: the entries of a procedure with its body and its postconditions.
- `SnapRout`: the final environments of a run and of its lowering.

## Key theorems

- `initEnvWF_S`: the initial environment is well formed for the lowered program.
- `lowerSnapshots_overapproximates`: the pass trace-overapproximates its input, up to the values
  of the conditions of the events and the ghosts of the final environment.
-/

namespace Cortex.LowerOld

open Imperative Lambda Strata.Logic Imperative.Specification.Transform Cortex.Sem
open CopyAssignedInputs (EvRel)

/-! ## The pass -/

section Pass

variable {Γ : UnorderedProgram}

theorem lowerProc_ok {p p' : Procedure}
    (h : (do pure { p with body := ← p.body.mapM (lowerSnapshots Γ p) } : Except String Procedure)
      = .ok p') :
    p' = snapProc Γ p ∧ ∀ b, p.body = some b → (snapLabels b).isEmpty = false →
      snapRefusal? Γ p b = none := by
  cases hb : p.body with
  | none =>
    simp only [hb, Option.mapM_none] at h
    cases h
    exact ⟨by simp [snapProc, hb], nofun⟩
  | some b =>
    simp only [hb, Option.mapM_some, lowerSnapshots] at h
    have he := List.isEmpty_iff (l := snapLabels b)
    by_cases hn : (snapLabels b).isEmpty = true
    · simp only [hn, ↓reduceIte] at h
      cases h
      exact ⟨by simp [snapProc, hb, he.1 hn], fun _ h h' => by
        cases Option.some.inj h; simp [hn] at h'⟩
    · cases hr : snapRefusal? Γ p b with
      | some m =>
        simp only [hn, Bool.false_eq_true, ↓reduceIte, hr, bind_pure_comp, Functor.map_map] at h
        cases h
      | none =>
        simp only [hn, Bool.false_eq_true, ↓reduceIte, hr, map_pure, bind_pure_comp] at h
        cases h
        refine ⟨by
          simp only [snapProc, List.isEmpty_iff, hb, Option.map_some, Procedure.mk.injEq,
            Option.some.injEq, right_eq_ite_iff, and_self, and_true, true_and]
          exact fun h => absurd (he.2 h) hn, fun _ h _ => by
          cases Option.some.inj h; exact hr⟩

theorem rel₂_map {R : Procedure → Procedure → Prop} {f : Procedure → Procedure}
    {ps ps' : List Procedure} (h : List.Rel₂ R ps ps') (hf : ∀ p p', R p p' → p' = f p) :
    ps' = ps.map f := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [ih, hf _ _ h]; rfl

theorem snapshotsPass_ok {q : Program} (h : snapshotsPass.run (.unordered Γ) = .ok q) :
    q = .unordered { Γ with procedures := Γ.procedures.map (snapProc (Program.unordered Γ).ctx) } ∧
      ((∀ p ∈ Γ.procedures, ∀ b, p.body = some b → (snapLabels b).isEmpty = true) ∨
        SnapHyps (Program.unordered Γ).ctx) := by
  simp only [snapshotsPass, Pass.onUnordered] at h
  split at h
  · cases h
  rename_i hty
  cases hm : Γ.procedures.mapM (fun p => (do
      pure { p with body := ← p.body.mapM (lowerSnapshots (Program.unordered Γ).ctx p) } :
        Except String Procedure)) with
  | error => rw [hm] at h; cases h
  | ok ps =>
  rw [hm] at h
  cases h
  have hr := mapM_except_rel₂ _ _ _ hm
  obtain rfl := rel₂_map hr fun _ _ h => (lowerProc_ok h).1
  refine ⟨rfl, ?_⟩
  by_cases hs : (Γ.procedures.any fun p => p.body.any fun b => !(snapLabels b).isEmpty) = true
  · refine .inr ⟨rfl, by simpa [hs] using hty, fun p hp => ?_⟩
    obtain ⟨_, -, h⟩ := hr.exists_of_mem_left hp
    exact (lowerProc_ok (Γ := (Program.unordered Γ).ctx) h).2
  · refine .inl fun p hp b hb => ?_
    simp only [List.any_eq_true, not_exists, not_and] at hs
    simpa [hb] using hs p hp

end Pass

/-! ## The variables of a lowered body -/

section Vars

variable {Γ : UnorderedProgram} {p : Procedure} {b : Body}

/-- A variable that a renamed condition reads is one the condition reads, or the flag, the ghost
or the variable of a read at a snapshot. -/
theorem fvs_renameLabels (rs : List (String × Core.CoreIdent)) : ∀ (e : LocExpr) y,
    y ∈ LocExpr.fvs (renameLabels rs e) →
      y ∈ LocExpr.fvs e ∨ ∃ r ∈ rs, y = flag r.1 ∨ y = ghost r.1 r.2 ∨ y = r.2
  | .read m (.var n) ty, y, h => by
    unfold renameLabels at h
    cases hl : labelOf? n with
    | none => rw [hl] at h; exact .inl h
    | some r =>
      rw [hl] at h
      by_cases hr : r ∈ rs
      · simp only [hr, ↓reduceIte] at h
        simp only [guardedRead, xread, LExpr.LExpr.getVars.eq_8, LExpr.LExpr.getVars.eq_4,
          Location.vars_var, Location.children_var, List.attach_nil, List.flatMap_nil,
          List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at h
        exact .inr ⟨r, hr, h⟩
      · simp only [hr, ↓reduceIte] at h; exact .inl h
  | .app m g e, y, h => by
    simp only [renameLabels, LocExpr.fvs, LExpr.getVars_app, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (fvs_renameLabels rs g y h).imp_left .inl
    · exact (fvs_renameLabels rs e y h).imp_left .inr
  | .eq m a c, y, h => by
    simp only [renameLabels, LocExpr.fvs, LExpr.getVars_eq, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (fvs_renameLabels rs a y h).imp_left .inl
    · exact (fvs_renameLabels rs c y h).imp_left .inr
  | .ite m c a e, y, h => by
    simp only [renameLabels, LocExpr.fvs, LExpr.getVars_ite, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · exact (fvs_renameLabels rs c y h).imp_left (.inl ∘ .inl)
    · exact (fvs_renameLabels rs a y h).imp_left (.inl ∘ .inr)
    · exact (fvs_renameLabels rs e y h).imp_left .inr
  | .const .. , _, h | .op .., _, h | .bvar .., _, h | .abs .., _, h | .quant .., _, h
  | .read _ (.field ..) _, _, h | .read _ (.elem ..) _, _, h | .read _ (.stateAt ..) _, _, h =>
    .inl h

/-- A variable that the lowering of a command reads or updates is one the command reads or
updates, or the flag, the ghost or the variable of a read at a snapshot. -/
theorem used_snapCmds {rs : List (String × Core.CoreIdent)} {ent : List Core.CoreIdent}
    {ty : Core.CoreIdent → LMonoTy} {c d : IRCmd} (hd : d ∈ snapCmds rs ent ty c) {y}
    (hy : y ∈ d.usedVars ++ d.updated) :
    y ∈ c.usedVars ++ c.updated ∨ ∃ r ∈ rs, y = flag r.1 ∨ y = ghost r.1 r.2 ∨ y = r.2 := by
  unfold snapCmds at hd
  split at hd
  · rename_i l md
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hd
      have hr' := List.mem_filter.1 hr
      simp only [IRCmd.usedVars, IRCmd.exprs, Location.exprs, xread, List.nil_append,
        List.flatMap_cons, LExpr.LExpr.getVars.eq_4, Location.vars_var, Location.children_var,
        List.attach_nil, List.flatMap_nil, List.append_nil, IRCmd.updated, Location.assigned,
        List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hy
      obtain rfl := beq_iff_eq.1 hr'.2
      exact .inr ⟨r, hr'.1, by rcases hy with h | h <;> simp only [h, true_or, or_true]⟩
    · split at hd
      · rename_i ha
        obtain ⟨r, hr, hrl⟩ := List.any_eq_true.1 ha
        obtain rfl := beq_iff_eq.1 hrl
        simp only [boolE, List.mem_cons, List.not_mem_nil, or_false, IRCmd.usedVars, IRCmd.exprs,
          Location.exprs, IRCmd.updated, Location.assigned, List.mem_append] at hd hy
        subst hd
        simp only [List.nil_append, List.flatMap_cons, LExpr.LExpr.getVars.eq_1, List.flatMap_nil,
          List.append_nil, List.not_mem_nil, List.mem_cons, or_false, false_or] at hy
        exact .inr ⟨r, hr, .inl hy⟩
      · cases hd
  · rename_i x t e md
    rcases List.mem_cons.1 hd with rfl | hd
    · exact .inl hy
    · split at hd
      · cases hd
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hd
        have hr' := List.mem_filter.1 hr
        obtain rfl := beq_iff_eq.1 hr'.2
        simp only [IRCmd.usedVars, IRCmd.exprs, xread, List.flatMap_cons, LExpr.LExpr.getVars.eq_4,
          Location.vars_var, Location.children_var, List.attach_nil, List.flatMap_nil,
          List.append_nil, IRCmd.updated, List.mem_cons, List.not_mem_nil, or_false] at hy
        exact .inr ⟨r, hr'.1, .inr (.inr hy)⟩
  all_goals
    obtain rfl := List.mem_singleton.1 hd
    first
    | exact .inl hy
    | simp only [IRCmd.usedVars, IRCmd.updated, IRCmd.exprs, List.flatMap_singleton,
        List.append_nil] at hy ⊢
      exact (fvs_renameLabels _ _ y hy).imp_left id

/-- A variable that the lowering of a command declares is one the command declares, or a ghost. -/
theorem declared_snapCmds {rs : List (String × Core.CoreIdent)} {ent : List Core.CoreIdent}
    {ty : Core.CoreIdent → LMonoTy} {c d : IRCmd} (hd : d ∈ snapCmds rs ent ty c) {y}
    (hy : y ∈ d.declared) : y ∈ c.declared ∨ GH y := by
  unfold snapCmds at hd
  split at hd
  · rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hd; cases hy
    · split at hd
      · obtain rfl := List.mem_singleton.1 hd; cases hy
      · cases hd
  · rcases List.mem_cons.1 hd with rfl | hd
    · exact .inl hy
    · split at hd
      · cases hd
      · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hd
        obtain rfl := List.mem_singleton.1 hy
        exact .inr (ghostStr_ghost _ _)
  all_goals
    obtain rfl := List.mem_singleton.1 hd
    first
    | exact .inl hy
    | cases hy

/-- The lowering of a command declares what the command declares. -/
theorem declared_sub_snapCmds {rs : List (String × Core.CoreIdent)} {ent : List Core.CoreIdent}
    {ty : Core.CoreIdent → LMonoTy} {c : IRCmd} {y} (hy : y ∈ c.declared) :
    ∃ d ∈ snapCmds rs ent ty c, y ∈ d.declared := by
  match c, hy with
  | .cmd (.init x t e md), hy => exact ⟨_, .head _, hy⟩

/-- The lowering of an `init` of a local read at a snapshot declares its ghosts. -/
theorem ghost_snapCmds {rs : List (String × Core.CoreIdent)} {ent : List Core.CoreIdent}
    {ty : Core.CoreIdent → LMonoTy} {x : Core.CoreIdent} {t e md} (hx : x ∉ ent)
    {r : String × Core.CoreIdent} (hr : r ∈ rs) (hrx : r.2 = x) :
    ∃ d ∈ snapCmds rs ent ty (.cmd (.init x t e md)), ghost r.1 r.2 ∈ d.declared := by
  refine ⟨.cmd (.init (ghost r.1 x) (.forAll [] (ty x)) (.det (xread x)) md), ?_, by
    simp [IRCmd.declared, hrx]⟩
  simp only [snapCmds, List.contains_iff_mem, hx, ↓reduceIte,
    List.mem_cons, List.mem_map, List.mem_filter, beq_iff_eq]
  exact .inr ⟨r, ⟨hr, hrx⟩, rfl⟩

/-- A variable that a lowered body declares is one the body declares, or a ghost or a flag. -/
theorem declared_snapBody {y : Core.CoreIdent} (hy : y ∈ (snapBody Γ p b).declared) :
    y ∈ b.declared ∨ GH y := by
  simp only [snapBody, Body.declared, List.flatMap_cons, List.mem_append, List.mem_flatMap,
    List.mem_map, Prod.exists] at hy
  rcases hy with ⟨c, hc, hy⟩ | ⟨t, blk, ⟨t', blk', hb, he⟩, hy⟩
  · right
    simp only [snapDecls, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨r, -, rfl⟩ | ⟨l, -, rfl⟩
    · obtain rfl := List.mem_singleton.1 hy; exact ghostStr_ghost _ _
    · obtain rfl := List.mem_singleton.1 hy; exact ghostStr_flag _
  · cases he
    obtain ⟨d, hd, hy⟩ := hy
    obtain ⟨c, hc, hd⟩ := List.mem_flatMap.1 hd
    refine (declared_snapCmds hd hy).imp_left fun h => ?_
    simp only [Body.declared, List.mem_flatMap, Prod.exists]
    exact ⟨t, blk', hb, c, hc, h⟩

/-- A lowered body declares what the body declares. -/
theorem declared_sub_snapBody {y : Core.CoreIdent} (hy : y ∈ b.declared) :
    y ∈ (snapBody Γ p b).declared := by
  simp only [Body.declared, List.mem_flatMap, Prod.exists] at hy
  obtain ⟨t, blk, hb, c, hc, hy⟩ := hy
  obtain ⟨d, hd, hy⟩ := declared_sub_snapCmds (rs := snapReads Γ b (snapLabels b))
    (ent := entryVars Γ p) (ty := ghostMono Γ p b) hy
  simp only [snapBody, Body.declared, List.flatMap_cons, List.mem_append, List.mem_flatMap,
    List.mem_map, Prod.exists]
  exact .inr ⟨t, _, ⟨t, blk, hb, rfl⟩, d, List.mem_flatMap.2 ⟨c, hc, hd⟩, hy⟩

/-- A variable that a lowered body reads or updates is one the body reads or updates, or the
flag, the ghost or the variable of a read at a snapshot. -/
theorem used_snapBody {y : Core.CoreIdent} (hy : y ∈ (snapBody Γ p b).used) :
    y ∈ b.used ∨ ∃ r ∈ snapReads Γ b (snapLabels b),
      y = flag r.1 ∨ y = ghost r.1 r.2 ∨ y = r.2 := by
  simp only [snapBody, Body.used, List.flatMap_cons, List.mem_append, List.mem_flatMap,
    List.mem_map, Prod.exists] at hy
  rcases hy with (⟨c, hc, hy⟩ | hy) | ⟨t, blk, ⟨t', blk', hb, he⟩, hy⟩
  · right
    simp only [snapDecls, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨r, hr, rfl⟩ | ⟨l, -, rfl⟩
    · simp only [IRCmd.usedVars, IRCmd.exprs, xread, List.flatMap_cons, LExpr.LExpr.getVars.eq_4,
        Location.vars_var, Location.children_var, List.attach_nil, List.flatMap_nil,
        List.append_nil, List.mem_cons, List.not_mem_nil, or_false, IRCmd.updated] at hy
      exact ⟨r, (List.mem_filter.1 hr).1, .inr (.inr hy)⟩
    · simp [IRCmd.usedVars, IRCmd.updated, IRCmd.exprs, boolE] at hy
  · simp only [TransferCmd.jump] at hy
    cases hy
  · cases he
    rcases hy with ⟨d, hd, hy⟩ | hy
    · obtain ⟨c, hc, hd⟩ := List.mem_flatMap.1 hd
      refine (used_snapCmds hd (List.mem_append.2 hy)).imp_left fun h => ?_
      simp only [Body.used, List.mem_flatMap, List.mem_append, Prod.exists]
      exact ⟨t, blk', hb, .inl ⟨c, hc, List.mem_append.1 h⟩⟩
    · left
      simp only [Body.used, List.mem_flatMap, List.mem_append, Prod.exists]
      exact ⟨t, blk', hb, .inr hy⟩

/-- A local read at a snapshot has an `init` in the body (`readOK`). -/
theorem local_init (hok : SnapOK Γ p b) {r : String × Core.CoreIdent}
    (hr : r ∈ snapReads Γ b (snapLabels b)) (hx : r.2 ∉ entryVars Γ p) :
    ∃ lb ∈ b.cfg.blocks, ∃ t e md, IRCmd.cmd (.init r.2 t e md) ∈ lb.2.cmds := by
  have hl := snapReads_label hr
  simp only [snapLabels, List.mem_flatMap, List.mem_filterMap, Prod.exists] at hl
  obtain ⟨t, blk, hb, c, hc, hcl⟩ := hl
  split at hcl
  · rename_i l md
    cases hcl
    have h := hok.reads r hr
    have hxc : (entryVars Γ p).contains r.2 = false := by simpa using hx
    simp only [readOK, Bool.and_eq_true, hxc, Bool.false_eq_true, ↓reduceIte] at h
    have h2 := List.all_eq_true.1 h.2.2 (t, blk) hb
    obtain ⟨s, u, hcs⟩ := List.append_of_mem hc
    rw [hcs] at h2
    rcases initBefore_snap s false h2 with h3 | ⟨t', e', md', h3⟩
    · cases h3
    · exact ⟨(t, blk), hb, t', e', md', by rw [hcs]; exact List.mem_append_left _ h3⟩
  · cases hcl

/-- A lowered body declares the flag and the ghost of each read at a snapshot. -/
theorem ghosts_declared (hok : SnapOK Γ p b) {r : String × Core.CoreIdent}
    (hr : r ∈ snapReads Γ b (snapLabels b)) :
    flag r.1 ∈ (snapBody Γ p b).declared ∧ ghost r.1 r.2 ∈ (snapBody Γ p b).declared := by
  simp only [snapBody, Body.declared, List.flatMap_cons, List.mem_append, List.mem_flatMap,
    List.mem_map, Prod.exists]
  refine ⟨.inl ⟨_, by
    simp only [snapDecls, List.mem_append, List.mem_map, List.mem_eraseDups]
    exact .inr ⟨r.1, ⟨r, hr, rfl⟩, rfl⟩, .head _⟩, ?_⟩
  by_cases hx : r.2 ∈ entryVars Γ p
  · refine .inl ⟨.cmd (.init (ghost r.1 r.2) (.forAll [] (ghostMono Γ p b r.2)) (.det (xread r.2))
      .empty), ?_, .head _⟩
    simp only [snapDecls, List.mem_append, List.mem_map, List.mem_filter, List.contains_iff_mem]
    exact .inl ⟨r, ⟨hr, by simpa using hx⟩, rfl⟩
  · obtain ⟨⟨t, blk⟩, hb, t', e', md', hc⟩ := local_init hok hr hx
    obtain ⟨d, hd, hy⟩ := ghost_snapCmds (ty := ghostMono Γ p b) (t := t') (e := e') (md := md')
      hx hr rfl
    exact .inr ⟨t, _, ⟨t, blk, hb, rfl⟩, d, List.mem_flatMap.2 ⟨_, hc, hd⟩, hy⟩

end Vars

public section

/-! ## The lowered entries -/

/-- The frame `fr` of the procedure `p` with its body lowered when it has a snapshot. -/
@[expose] def snapFrame (Γ : UnorderedProgram) (p : Procedure) (fr : Frame) : Frame :=
  { fr with body := if (snapLabels fr.body).isEmpty then fr.body else snapBody Γ p fr.body }

/-- The entry `e` with the body of its frame lowered as the pass lowers the body of the procedure
of its name (`snapFrame`). -/
@[expose] def snapEntryOf (Γ : UnorderedProgram) (e : Entry) : Option Entry :=
  (Γ.findProcedure? e.frame.proc).map fun p => { e with frame := snapFrame Γ p e.frame }

/-- The entries of `lowerSnapshots_overapproximates`: the frame of a procedure of `Γ` with its
body, and the postconditions of that procedure. An entry whose frame runs another body than its
procedure's, or whose postconditions are not its procedure's, is outside the theorem. Core verifies
each procedure's body against that procedure's own contract, which is an entry of this form; the
Cortex semantics has no definition of those entries, so no lemma here shows that they meet
`SnapPre`. -/
@[expose] def SnapPre (Γ : UnorderedProgram) (e : Entry) : Prop :=
  ∃ p, Γ.findProcedure? e.frame.proc = some p ∧ p.body = some e.frame.body ∧ p.ensures = e.ensures

/-- The final environments of a run and of its lowering: the same factory, and the same store off
the ghost namespace, the names with the prefix `@` under which the lowered snapshots bind their
values. The prefix `@` is reserved (`reservedPrefixes`), so no name of the input has it, and the
comparison leaves out only names the lowering adds. -/
@[expose] def SnapRout (ρ ρ' : Imperative.Env Core.Expression) : Prop :=
  ρ'.factory = ρ.factory ∧ Off GH ρ.store ρ'.store

end

/-! ## The initial environment of the lowered program -/

section WF

variable {Γ : UnorderedProgram}

/-- A store whose names have no reserved prefix `@` binds no ghost. -/
theorem ghost_free {params : Core.Logic.InitEnvWFParams} {Γ' : UnorderedProgram} {fr : Frame}
    {ρ : Imperative.Env Core.Expression} (h : CortexInitEnvWF Γ' (params.extend ["@"]) fr ρ)
    {y : Core.CoreIdent} (hy : GH y) : ρ.store y = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun v hv => ?_
  simp only [GH, ghostStr] at hy
  have hne : y ≠ entryHeapVar := by rintro rfl; simp [entryHeapVar] at hy
  refine h.reservedFresh y hne (by simp [hv]) "@" (List.mem_append_left _ (.head _)) ?_
  cases hc : y.name.toList with
  | nil => simp [hc] at hy
  | cons c cs => simp_all [List.isPrefixOf]

theorem snapProc_frame {p : Procedure} {fr : Frame} (hb : p.body = some fr.body) :
    (snapProc Γ p).body = some (snapFrame Γ p fr).body := by
  simp only [snapProc, hb, snapFrame, Option.map_some]

theorem procOf_S {p : Procedure} {fr : Frame} (hp : Γ.findProcedure? fr.proc = some p)
    (hb : p.body = some fr.body) : (snapFrame Γ p fr).procOf (withS Γ) = snapProc Γ p :=
  Frame.procOf_eq (by simp only [snapFrame, findProcedure_S, hp, Option.map_some])
    (snapProc_frame hb)

theorem checkHandlers_nil' {Γ' : UnorderedProgram} {b : Body} (h : b.handlers = []) :
    b.checkHandlers Γ' = .ok () := by
  simp [Body.checkHandlers, h]; rfl

/-- **The initial environment of a run is well formed for the lowered program**, from the lowered
frame, when it binds no name with the prefix `@`. -/
theorem initEnvWF_S (hH : SnapHyps Γ) {params : Core.Logic.InitEnvWFParams} {fr : Frame}
    {ρ : Imperative.Env Core.Expression} {p : Procedure} (hp : Γ.findProcedure? fr.proc = some p)
    (hb : p.body = some fr.body) (h : CortexInitEnvWF Γ (params.extend ["@"]) fr ρ) :
    CortexInitEnvWF (withS Γ) params (snapFrame Γ p fr) ρ where
  toWellFormedSemanticEval := h.toWellFormedSemanticEval
  storeWellDefined := h.storeWellDefined
  refTag := refTag_procs (arrayTysKept_S hH) h.refTag
  heapApi := heapApi_procs (arrayTysKept_S hH) h.heapApi
  procsWF q' hq' b' hb' := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
    obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.1 hb'
    obtain ⟨h1, h2, h3⟩ := h.procsWF q hq b₀ hb₀
    refine ⟨h1, h2, ?_⟩
    rw [checkHandlers_procs]
    split
    · exact h3
    · exact checkHandlers_nil' (hH.snapOK hq b₀ hb₀ (Bool.eq_false_iff.2 ‹_›)).handlers
  entryHandlers := by
    rw [checkHandlers_procs]
    simp only [snapFrame]
    split
    · exact h.entryHandlers
    · exact checkHandlers_nil'
        (hH.snapOK (List.mem_of_find?_eq_some hp) _ hb (Bool.eq_false_iff.2 ‹_›)).handlers
  entryReadsDefined x hx hxd := by
    simp only [snapFrame] at hx hxd ⊢
    split at hx
    · rename_i hn
      simp only [hn, ↓reduceIte] at hxd
      exact h.entryReadsDefined x hx hxd
    · rename_i hn
      simp only [hn, Bool.false_eq_true, ↓reduceIte] at hxd
      have hok := hH.snapOK (List.mem_of_find?_eq_some hp) _ hb (by simpa using hn)
      rcases used_snapBody hx with hx | ⟨r, hr, rfl | rfl | rfl⟩
      · exact h.entryReadsDefined x hx fun hd => hxd (declared_sub_snapBody hd)
      · exact absurd (ghosts_declared hok hr).1 hxd
      · exact absurd (ghosts_declared hok hr).2 hxd
      · by_cases hx' : r.2 ∈ entryVars Γ p
        · have h' := hok.reads r hr
          have hxc : (entryVars Γ p).contains r.2 = true := by simpa using hx'
          simp only [readOK, Bool.and_eq_true, hxc, ↓reduceIte, List.contains_iff_mem,
            Bool.not_eq_true'] at h'
          exact h.entryReadsDefined _ h'.2.1 (by simpa using h'.2.2)
        · obtain ⟨_, hlb, t, e, md, hc⟩ := local_init hok hr hx'
          refine absurd (declared_sub_snapBody ?_) hxd
          simp only [Body.declared, List.mem_flatMap]
          exact ⟨_, hlb, _, hc, .head _⟩
  entryDeclaredUndefined x hx := by
    simp only [snapFrame] at hx
    split at hx
    · exact h.entryDeclaredUndefined x hx
    · exact (declared_snapBody hx).elim (h.entryDeclaredUndefined x) (ghost_free h)
  globalsTyped := by rw [eraseTy_procs]; exact h.globalsTyped
  paramsTyped q hq' xt hx v hv := by
    rw [findProcedure_S] at hq'
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hq'
    rw [eraseTy_procs]
    exact h.paramsTyped q hq xt hx v hv
  inputsBound := Frame.inputsBound_of (st := fr) rfl (fun q hq' => by
    rw [findProcedure_S] at hq'
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hq'
    exact ⟨q, hq, rfl⟩) (fun _ h => h) h.inputsBound
  entryHeap := h.entryHeap
  entryRefsBound q hq' hin x hx := by
    rw [findProcedure_S] at hq'
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hq'
    have hr : refInputs (withS Γ) (snapProc Γ q) = refInputs Γ q := by
      simp only [refInputs, safeMono?, eraseTy_procs]; rfl
    exact h.entryRefsBound q hq hin x (hr ▸ hx)
  reservedFresh n hn hs pr hpr := h.reservedFresh n hn hs pr (List.mem_append_right _ hpr)

/-- The frame of a lowered entry runs the lowered body with the variables and the exit checks of
the input's frame. -/
theorem toFr_S (hH : SnapHyps Γ) {p : Procedure} {fr : Frame}
    (hp : Γ.findProcedure? fr.proc = some p) (hb : p.body = some fr.body) :
    (snapFrame Γ p fr).toFr (withS Γ) = { fr.toFr Γ with body := (snapFrame Γ p fr).body } := by
  have hok := hH.snapOK (List.mem_of_find?_eq_some hp)
  simp only [Frame.toFr, procOf_S hp hb, Frame.procOf_eq hp hb,
    procVars_S hok (Γ' := withS Γ) rfl, exitChecks_S hok (Γ' := withS Γ) rfl]
  rfl

/-- The entry configuration of a lowered entry. -/
theorem entryCfg_S (hH : SnapHyps Γ) {p : Procedure} {fr : Frame}
    (hp : Γ.findProcedure? fr.proc = some p) (hb : p.body = some fr.body)
    (ρ : Imperative.Env Core.Expression) :
    (snapFrame Γ p fr).entryCfg (withS Γ) ρ =
      .inBlock (({ fr.toFr Γ with body := (snapFrame Γ p fr).body } : Fr).cfg Γ)
        (snapFrame Γ p fr).body.cfg.entry ((entryChecks Γ (fr.procOf Γ)).map .cmd)
        (.jump (snapFrame Γ p fr).body.cfg.entry) (.init ρ (entryHeap ρ.factory ρ.store)) := by
  have hok := hH.snapOK (List.mem_of_find?_eq_some hp)
  simp only [Frame.entryCfg, toFr_S hH hp hb, frCfg_S, procOf_S hp hb, Frame.procOf_eq hp hb,
    entryChecks_S hok (Γ' := withS Γ) rfl]
  rfl

theorem snapProc_id {p : Procedure}
    (h : ∀ b, p.body = some b → (snapLabels b).isEmpty = true) : snapProc Γ p = p := by
  cases p with
  | mk n i o t _ body =>
    cases body with
    | none => rfl
    | some b => simp [snapProc, List.isEmpty_iff.1 (h b rfl)]

end WF

/-- Programs with the same context have the same language. -/
theorem cortex_ctx {P P' : Program} (h : P.ctx = P'.ctx) :
    EventLang.cortex P = EventLang.cortex P' := by
  simp only [EventLang.cortex, h]

public section

/-- **`LowerOld.snapshotsPass` trace-overapproximates its input**, with events of conditions of
the same values (`EvRel`) and final environments with the same factory that agree off the ghost
namespace (`SnapRout`): from the same initial environment, which binds no name with the prefix `@`
(the input's gate is `params` extended with it), every run of the input from an entry of a
procedure with its body and its postconditions (`SnapPre`) has a run of the output from the
entry with its body lowered (`snapEntryOf`) whose events are those of the run up to the values of
their conditions, and a run that ends has one that ends in such an environment; the initial
environment is well formed for the output. The input's gate excludes only initial stores that
bind a name with the prefix `@`, which `reservedPrefixes` reserves, so a store that binds only
names of a program the route accepts is not excluded. -/
theorem lowerSnapshots_overapproximates {Γ : UnorderedProgram} {q : Program}
    (h : snapshotsPass.run (.unordered Γ) = .ok q) (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTracesUptoWhen EvRel (· = ·) SnapRout
      (EventLang.cortex (.unordered Γ)) (EventLang.cortex q)
      (snapEntryOf (Program.unordered Γ).ctx) (SnapPre (Program.unordered Γ).ctx)
      (params.extend ["@"]) params := by
  obtain ⟨rfl, hcase⟩ := snapshotsPass_ok h
  intro st st' hT hpre ρ₀ ρ₀' hρ hwf
  cases hρ
  obtain ⟨p, hfp, hpb, hens⟩ := hpre
  simp only [snapEntryOf, hfp, Option.map_some] at hT
  cases hT
  have hp := List.mem_of_find?_eq_some hfp
  rcases hcase with hplain | hH
  · have hn := hplain p hp _ hpb
    have hid : ∀ p ∈ Γ.procedures, snapProc (Program.unordered Γ).ctx p = p :=
      fun p hp => snapProc_id (hplain p hp)
    have hfr : snapFrame (Program.unordered Γ).ctx p st.frame = st.frame := by
      simp only [snapFrame, hn, ↓reduceIte]
    rw [hfr, List.map_congr_left hid, List.map_id']
    refine ⟨fun cfg τ htr => ⟨cfg, τ, htr, EvRel.refl _⟩,
      fun ρ' τ htr => ⟨ρ', τ, htr, ⟨rfl, fun _ _ => rfl⟩, EvRel.refl _⟩,
      fun _ ρ' τ htr => ⟨ρ', τ, htr, ⟨rfl, fun _ _ => rfl⟩, EvRel.refl _⟩,
      { hwf with reservedFresh := fun n hn hs pr hpr =>
          hwf.reservedFresh n hn hs pr (List.mem_append_right _ hpr) }⟩
  · have hok := hH.snapOK hp _ hpb
    have hq := Frame.procOf_eq hfp hpb
    have hfr : FrOK (Program.unordered Γ).ctx p st.frame.body
        (st.frame.toFr (Program.unordered Γ).ctx) :=
      ⟨rfl, by simp only [Frame.toFr, hq], by simp only [Frame.toFr, hq]⟩
    have htyped := cortex_reachable_typed (st := st) hH.typed hwf hfp hpb (.refl _)
    have hcfg : CfgR (Program.unordered Γ).ctx p st.frame.body
        (st.frame.toFr (Program.unordered Γ).ctx) (st.frame.entryCfg (Program.unordered Γ).ctx ρ₀)
        ((snapFrame (Program.unordered Γ).ctx p st.frame).entryCfg
          (withS (Program.unordered Γ).ctx) ρ₀) := by
      rw [entryCfg_S hH hfp hpb]
      by_cases hn : (snapLabels st.frame.body).isEmpty = true
      · rw [cfgR_plain hn]
        simp only [snapFrame, hn, ↓reduceIte]
        rfl
      · have hn' := Bool.eq_false_iff.2 hn
        have hok := hok hn'
        rw [cfgR_snap hn']
        simp only [snapFrame, hn', Bool.false_eq_true, ↓reduceIte]
        refine snapCfg_pre ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, fun _ => rfl, fun r hr hx => ?_,
          fun r hr hx => ?_, fun y hy => ghost_free hwf hy⟩, fun c hc => ?_⟩
        · have h' := hok.reads r hr
          have hxc : (entryVars (Program.unordered Γ).ctx p).contains r.2 = true := by
            simpa using hx
          simp only [readOK, Bool.and_eq_true, hxc, ↓reduceIte, List.contains_iff_mem,
            Bool.not_eq_true'] at h'
          exact hwf.entryReadsDefined _ h'.2.1 (by simpa using h'.2.2)
        · obtain ⟨_, hlb, t, e, md, hc⟩ := local_init hok hr hx
          refine hwf.entryDeclaredUndefined _ ?_
          simp only [Body.declared, List.mem_flatMap]
          exact ⟨_, hlb, _, hc, .head _⟩
        · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
          obtain ⟨l, e, md, rfl⟩ := entryChecks_assume hc₀
          exact ⟨l, e, md, rfl⟩
    have key : ∀ {τ c₁}, ReflTransTrace (StepCortex (Program.unordered Γ).ctx
        (EvalIRCmd (Program.unordered Γ).ctx)) (st.frame.entryCfg (Program.unordered Γ).ctx ρ₀)
        τ c₁ → ∃ c₁' τ', ReflTransTrace (StepCortex (withS (Program.unordered Γ).ctx)
          (EvalIRCmd (withS (Program.unordered Γ).ctx)))
          ((snapFrame (Program.unordered Γ).ctx p st.frame).entryCfg
            (withS (Program.unordered Γ).ctx) ρ₀) τ' c₁' ∧ EvRel τ τ' ∧
          CfgR (Program.unordered Γ).ctx p st.frame.body
            (st.frame.toFr (Program.unordered Γ).ctx) c₁ c₁' :=
      fun htr => runs_snap hH hwf.var htr p _ _ _ hp hpb hfr hcfg rfl htyped
    have hrun : ∀ {τ d}, (EventLang.cortex (.unordered Γ)).traceStar
        ((EventLang.cortex (.unordered Γ)).stmtCfg st ρ₀) τ d →
        ∃ d' τ', ReflTransTrace (StepProc (withS (Program.unordered Γ).ctx)
          (EvalIRCmd (withS (Program.unordered Γ).ctx))) (.running st.ensures st.frame.inputs
            st.frame.outputs ρ₀.store ((snapFrame (Program.unordered Γ).ctx p st.frame).entryCfg
              (withS (Program.unordered Γ).ctx) ρ₀)) τ' d' ∧
          EvRel τ τ' ∧ ∀ ρ, d = .done ρ → ∃ ρ', d' = .done ρ' ∧ SnapRout ρ ρ' := by
      intro τ d htr
      rcases StepProc.run_cases htr with ⟨c', rfl, h'⟩ | ⟨s, evs₁, rfl, h', rfl⟩
      · obtain ⟨c₁', τ', htr', hrel, -⟩ := key h'
        exact ⟨_, _, StepProc.run_running htr', hrel, fun _ h => nomatch h⟩
      · obtain ⟨c₁', τ', htr', hrel, hc⟩ := key h'
        by_cases hn : (snapLabels st.frame.body).isEmpty = true
        · rw [cfgR_plain hn] at hc
          subst hc
          refine ⟨_, _, StepProc.run_done htr', hrel.append ?_, fun ρ h => ?_⟩
          · rw [show ensuresEvents (withS (Program.unordered Γ).ctx) =
              ensuresEvents (Program.unordered Γ).ctx from ensuresEvents_procs]
            exact EvRel.refl _
          · cases h; exact ⟨_, rfl, rfl, fun _ _ => rfl⟩
        · have hn' := Bool.eq_false_iff.2 hn
          rw [cfgR_snap hn'] at hc
          cases c₁' <;> simp only [SnapCfg] at hc
          rename_i t
          refine ⟨_, _, StepProc.run_done htr', hrel.append (ensuresEvents_rel hc
            (by rw [← hens]; exact (hok hn').ensures) _ _ _), fun ρ h => ?_⟩
          cases h
          exact ⟨t.env, rfl, hc.factory, hc.store⟩
    refine ⟨fun cfg τ htr => (hrun htr).elim fun d' ⟨τ', h1, h2, _⟩ => ⟨d', τ', h1, h2⟩,
      fun ρ' τ htr => ?_, fun _ ρ' τ htr => ?_, initEnvWF_S hH hfp hpb hwf⟩
    all_goals
      obtain ⟨d', τ', htr', hrel, hd⟩ := hrun htr
      obtain ⟨ρ'', rfl, hR⟩ := hd ρ' rfl
      exact ⟨ρ'', τ', htr', hR, hrel⟩

end -- public section

end Cortex.LowerOld
