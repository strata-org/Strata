/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerOldSnapProps
public import Strata.Languages.Cortex.TrivialPassesCorrect
public import Strata.Languages.Cortex.TypedRunProps
import all Strata.Languages.Cortex.LowerOld
import all Strata.Languages.Cortex.LowerOldSnapProps
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.AST
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.Location
import all Strata.Languages.Cortex.TypedRunProps
import all Strata.Languages.Cortex.CopyAssignedInputsSim
import Strata.Languages.Cortex.SemanticsProps
import Strata.Languages.Cortex.SafeRefsProps
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCall
import Strata.DL.Lambda.LExprWFProps
import all Strata.DL.Lambda.LExpr
import all Strata.Languages.Core.Identifiers

/-! # The runs of a program simulated by its lowering of snapshots

A run of a body without snapshots is a run of the same body in the lowered program, with the same
states; a run of a body with snapshots is simulated by a run of its lowering (`snapBody`), in a
state that agrees with the input's off the ghost namespace and holds each ghost and flag as the
snapshots of the input's state determine them (`SnapSt`).

## Key definitions

- `snapProc`, `withS`: the lowered procedures and program.
- `SnapAg`, `SnapSt`, `SnapCfg`, `CfgR`: the relations of states and configurations.

## Key theorems

- `init_step`, `set_step`: the writes of the ghosts and the flags.
- `checkEval`, `check_step`: a check reads at a snapshot what its lowering reads.

`runs_snap` (`LowerOldSnapRun.lean`) simulates the runs of the input, and
`lowerSnapshots_overapproximates` (`LowerOldSnapCorrect.lean`) is the correctness of the pass.
-/

namespace Cortex.LowerOld

open Imperative Lambda Cortex.Sem
open CopyAssignedInputs (SameCond EvRel)
open Cortex.HeapExplicit (TypedStore declAnn GlobalsAnn CallArgsTyped evalCmdE_init evalCmdE_set
  written_only)

public section

/-! ## The lowered program -/

/-- The procedure `p` with its body lowered when the body has a snapshot. -/
@[expose] def snapProc (Γ : UnorderedProgram) (p : Procedure) : Procedure :=
  { p with body := p.body.map fun b => if (snapLabels b).isEmpty then b else snapBody Γ p b }

/-- The program `Γ` with its procedures lowered (`snapProc`). -/
abbrev withS (Γ : UnorderedProgram) : UnorderedProgram :=
  { Γ with procedures := Γ.procedures.map (snapProc Γ) }

/-- The facts about the input of the simulation: the program is its own context, it is typed,
and no body with a snapshot is refused. -/
structure SnapHyps (Γ : UnorderedProgram) : Prop where
  ctx : (Program.unordered Γ).ctx = Γ
  typed : ProgTyped Γ = true
  ok : ∀ p ∈ Γ.procedures, ∀ b, p.body = some b → (snapLabels b).isEmpty = false →
    snapRefusal? Γ p b = none

/-! ## The relations -/

/-- The output's state `t` agrees with the input's `s` off the ghost namespace, with the same
factory, heap, exception and entry state; `t` records no snapshot, `s` none at a label that is no
snapshot label of `ls`, and `s` binds no ghost. -/
structure SnapAg (ls : List String) (s t : CState) : Prop where
  factory : t.env.factory = s.env.factory
  heap : t.heap = s.heap
  exn : t.exn = s.exn
  store : Off GH s.env.store t.env.store
  entry : t.times.entry = s.times.entry
  tsnap : ∀ l, t.times.snapshots l = none
  ssnap : ∀ l, l ∉ ls → s.times.snapshots l = none
  sfree : ∀ y, GH y → s.env.store y = none

/-- The output's state `t` of a run of the lowered body `b` of `p` simulates the input's `s`: they
agree off the ghosts (`SnapAg`); for each read `(l, x)` at a snapshot, the flag of `l` holds
whether `s` recorded the snapshot `l`, the ghost of `(l, x)` is bound exactly when `x` is, to a
value of the type of `x`, and to the value of `x` at the snapshot when there is one, after which
`x` stays bound; and every entry variable read at a snapshot is bound. -/
structure SnapSt (Γ : UnorderedProgram) (p : Procedure) (b : Body) (s t : CState) : Prop
    extends SnapAg (snapLabels b) s t where
  flag : ∀ r ∈ snapReads Γ b (snapLabels b), t.env.store (flag r.1) =
    some (SemValue.ofBool s.env.factory.model.tcInterp (s.times.snapshots r.1).isSome)
  gbound : ∀ r ∈ snapReads Γ b (snapLabels b),
    (t.env.store (ghost r.1 r.2)).isSome = (s.env.store r.2).isSome
  gty : ∀ r ∈ snapReads Γ b (snapLabels b), ∀ v, t.env.store (ghost r.1 r.2) = some v →
    IsOfTy s.env.factory v (ghostMono Γ p b r.2)
  taken : ∀ r ∈ snapReads Γ b (snapLabels b), ∀ E, s.times.snapshots r.1 = some E →
    t.env.store (ghost r.1 r.2) = E.store r.2 ∧ (s.env.store r.2).isSome
  entb : ∀ r ∈ snapReads Γ b (snapLabels b), r.2 ∈ entryVars Γ p → (s.env.store r.2).isSome

/-- The checked commands of a command of the input's body `b` of `p`. -/
abbrev ck (Γ : UnorderedProgram) (p : Procedure) (c : IRCmd) : List IRCmd :=
  checkedCmd Γ (procVars Γ p) c

/-- The checked commands of the lowering of a command of the input's body `b` of `p`. -/
abbrev K (Γ : UnorderedProgram) (p : Procedure) (b : Body) (c : IRCmd) : List IRCmd :=
  (snapCmds (snapReads Γ b (snapLabels b)) (entryVars Γ p) (ghostMono Γ p b) c).flatMap (ck Γ p)

/-- The frame `fr` runs the body `b` of `p`, checking the constrained variables of `p`. -/
structure FrOK (Γ : UnorderedProgram) (p : Procedure) (b : Body) (fr : Fr) : Prop where
  body : fr.body = b
  vars : fr.vars = procVars Γ p
  exits : fr.exits = exitChecks Γ p

/-- The frame of the lowering of `b`. -/
abbrev frS (Γ : UnorderedProgram) (p : Procedure) (b : Body) (fr : Fr) : Fr :=
  { fr with body := snapBody Γ p b }

/-- The state of the input inside the block `t` of the body `b` of `p` with the remaining
commands `cs`, and the output's remaining commands `ds`: the block's commands are `done ++ rest`,
`cs` runs the checked commands of `rest` and `ds` those of their lowering, both after the same
commands `pre` and before the same commands `X`, which run as they are (`plainOK`); every
variable but the heap variable that an `init` of `done` declares is bound. -/
@[expose] def InB (Γ : UnorderedProgram) (p : Procedure) (b : Body) (t : Label)
    (cs ds : List IRCmd) (tr : TransferCmd Label CortexExpression) (s : CState) : Prop :=
  ∃ blk done rest pre X, b.cfg.blocks.lookup t = some blk ∧ blk.cmds = done ++ rest ∧
    blk.transfer = tr ∧ cs = pre ++ rest.flatMap (ck Γ p) ++ X ∧
    ds = pre ++ rest.flatMap (K Γ p b) ++ X ∧
    (∀ c ∈ pre ++ X, plainOK Γ (snapLabels b) (entryVars Γ p) (snapReads Γ b (snapLabels b)) c) ∧
    ∀ y ty e md, IRCmd.cmd (.init y ty e md) ∈ done → y ≠ heapIdent → (s.env.store y).isSome

/-- The state from which the lowering of `b` declares its ghosts and flags: no exception, no
snapshot, every entry variable read at a snapshot bound, every other variable read at a snapshot
unbound, and no ghost bound. -/
structure EntryOK (Γ : UnorderedProgram) (p : Procedure) (b : Body) (s : CState) : Prop where
  exn : s.exn = none
  snaps : ∀ l, s.times.snapshots l = none
  entb : ∀ r ∈ snapReads Γ b (snapLabels b), r.2 ∈ entryVars Γ p → (s.env.store r.2).isSome
  loc : ∀ r ∈ snapReads Γ b (snapLabels b), r.2 ∉ entryVars Γ p → s.env.store r.2 = none
  free : ∀ y, GH y → s.env.store y = none

/-- The configurations of a run of the body `b` of `p` with a snapshot in the frame `fr`, and of
its lowering: before the jump to the entry block, with the same state and the same assumptions
left; before a block; in a block (`InB`); and at a return or an exception, in states that agree
off the ghosts. -/
@[expose] def SnapCfg (Γ : UnorderedProgram) (p : Procedure) (b : Body) (fr : Fr) :
    CConfig → CConfig → Prop
  | .atBlock g t s, .atBlock g' t' st =>
    g = fr.cfg Γ ∧ g' = (frS Γ p b fr).cfg Γ ∧ t' = t ∧ SnapSt Γ p b s st
  | .inBlock g t cs tr s, .inBlock g' t' ds tr' st =>
    g = fr.cfg Γ ∧ g' = (frS Γ p b fr).cfg Γ ∧
    ((t = b.cfg.entry ∧ t' = snapEntry ∧ tr = .jump b.cfg.entry ∧ tr' = .jump snapEntry ∧
        ds = cs ∧ st = s ∧ EntryOK Γ p b s ∧ ∀ c ∈ cs, ∃ l e md, c = .cmd (.assume l e md)) ∨
      (t' = t ∧ tr' = tr ∧ SnapSt Γ p b s st ∧ InB Γ p b t cs ds tr s))
  | .returned s, .returned st => SnapAg (snapLabels b) s st
  | .raised s v, .raised st v' => v' = v ∧ SnapAg (snapLabels b) s st
  | _, _ => False

/-- The configurations of a run of the body `b` of `p` in the frame `fr` and of the output: the
same configuration for a body without snapshots, `SnapCfg` otherwise. -/
@[expose] def CfgR (Γ : UnorderedProgram) (p : Procedure) (b : Body) (fr : Fr) (c c' : CConfig) :
    Prop :=
  if (snapLabels b).isEmpty then c' = c else SnapCfg Γ p b fr c c'

/-- The results of a run of the body `b`: the same for a body without snapshots, results in
states that agree off the ghosts otherwise. -/
@[expose] def ResR (b : Body) (r r' : RunResult) : Prop :=
  if (snapLabels b).isEmpty then r' = r else match r, r' with
    | .returned s, .returned st => SnapAg (snapLabels b) s st
    | .raised s v, .raised st v' => v' = v ∧ SnapAg (snapLabels b) s st
    | _, _ => False

/-! ## The context of the lowered program -/

section Ctx

variable {Γ : UnorderedProgram}

theorem findProcedure_S (n : ProcName) :
    (withS Γ).findProcedure? n = (Γ.findProcedure? n).map (snapProc Γ) := by
  simp only [UnorderedProgram.findProcedure?, List.find?_map]; rfl

theorem procConstrained_S : procConstrained (withS Γ) = procConstrained Γ := by
  funext q
  simp only [procConstrained, ← List.map_reverse, List.find?_map]
  rw [show ((fun p => p.name == q) ∘ snapProc Γ) = fun p => p.name == q from rfl]
  cases Γ.procedures.reverse.find? (·.name == q) <;> rfl

theorem isAbstract_S (p : Procedure) : (snapProc Γ p).isAbstract = p.isAbstract := by
  unfold snapProc Procedure.isAbstract
  cases hb : p.body with
  | none => rfl
  | some b =>
    simp only [Option.map_some]
    split <;> simp [snapBody]

theorem frCfg_S : Fr.cfg (withS Γ) = Fr.cfg Γ := frCfg_procs procConstrained_S

theorem checkedCmd_S : checkedCmd (withS Γ) = checkedCmd Γ := checkedCmd_procs procConstrained_S

theorem callGlobals_S (Γ' : UnorderedProgram) (p : Procedure) :
    callGlobals Γ' (snapProc Γ p) = callGlobals Γ' p := by
  simp only [callGlobals, contractGlobals, snapProc, Option.isNone_map]; rfl

theorem callGlobals_withS (p : Procedure) : callGlobals (withS Γ) p = callGlobals Γ p := rfl

/-- The constrained variables of a lowered procedure are those of the procedure. -/
theorem constrainedVars_S {p : Procedure} (hok : ∀ b, p.body = some b →
    (snapLabels b).isEmpty = false → SnapOK Γ p b) {Γ' : UnorderedProgram}
    (hc : Γ'.constrained = Γ.constrained) (ps : List (Core.Expression.Ident × LTy)) :
    constrainedVars Γ' ps (snapProc Γ p).body = constrainedVars Γ' ps p.body := by
  unfold snapProc
  cases hb : p.body with
  | none => rfl
  | some b =>
    simp only [Option.map_some]
    split
    · rfl
    · exact constrainedVars_snapBody hc (hok b hb (Bool.eq_false_iff.2 ‹_›)) ps

theorem procVars_S {p : Procedure} (hok : ∀ b, p.body = some b →
    (snapLabels b).isEmpty = false → SnapOK Γ p b) {Γ' : UnorderedProgram}
    (hc : Γ'.constrained = Γ.constrained) : procVars Γ' (snapProc Γ p) = procVars Γ' p := by
  simp only [procVars, constrainedVars_S hok hc]; rfl

theorem exitChecks_S {p : Procedure} (hok : ∀ b, p.body = some b →
    (snapLabels b).isEmpty = false → SnapOK Γ p b) {Γ' : UnorderedProgram}
    (hc : Γ'.constrained = Γ.constrained) : exitChecks Γ' (snapProc Γ p) = exitChecks Γ' p := by
  simp only [exitChecks, constrainedVars_S hok hc]; rfl

theorem entryChecks_S {p : Procedure} (hok : ∀ b, p.body = some b →
    (snapLabels b).isEmpty = false → SnapOK Γ p b) {Γ' : UnorderedProgram}
    (hc : Γ'.constrained = Γ.constrained) : entryChecks Γ' (snapProc Γ p) = entryChecks Γ' p := by
  simp only [entryChecks, constrainedVars_S hok hc]; rfl

theorem SnapHyps.snapOK (hH : SnapHyps Γ) {p : Procedure} (hp : p ∈ Γ.procedures) :
    ∀ b, p.body = some b → (snapLabels b).isEmpty = false → SnapOK Γ p b :=
  fun b hb hne => SnapOK.of (hH.ok p hp b hb hne)

theorem requiresEvents_S (p : Procedure) :
    requiresEvents (withS Γ) (snapProc Γ p) = requiresEvents Γ p := by
  rw [requiresEvents_procs]; rfl

theorem assumeEnsuresEvents_S (p : Procedure) :
    assumeEnsuresEvents (withS Γ) (snapProc Γ p) = assumeEnsuresEvents Γ p := by
  rw [assumeEnsuresEvents_procs]; rfl

theorem raiseSummary_S (c : IRCmd) : raiseSummary (withS Γ) c = raiseSummary Γ c := by
  have hs : ∀ q, raiseSummary.callSummary (withS Γ) q = raiseSummary.callSummary Γ q :=
      fun q => by
    simp only [raiseSummary.callSummary, findProcedure_S]
    cases Γ.findProcedure? q <;> rfl
  cases c <;> simp only [raiseSummary, hs]

theorem uncaughtEvents_S : uncaughtEvents (withS Γ) = uncaughtEvents Γ := by
  funext f σ c; simp only [uncaughtEvents, raiseSummary_S]

/-- The array types the lowering of a command mentions are those of the command. -/
theorem cmdArrayTys_snapCmds {p : Procedure} {b : Body} (hok : SnapOK Γ p b) (c : IRCmd) :
    (snapCmds (snapReads Γ b (snapLabels b)) (entryVars Γ p) (ghostMono Γ p b) c).flatMap
      cmdArrayTys = cmdArrayTys c := by
  have hg : ∀ r ∈ snapReads Γ b (snapLabels b), monoArrayTys (ghostMono Γ p b r.2) = [] :=
    fun r hr => by
      obtain ⟨-, -, -, ⟨m, hm, -, -, hm'⟩, -⟩ := readOK_spec (hok.reads r hr)
      rw [ghostMono_eq hm, hm']
  cases c with
  | cmd c =>
    cases c with
    | init x t e md =>
      simp only [snapCmds, List.flatMap_cons]
      split
      · simp
      · rw [List.flatMap_eq_nil_iff.2 fun c hc => ?_, List.append_nil]
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
        have hr' := List.mem_filter.1 hr
        rw [show x = r.2 from (beq_iff_eq.1 hr'.2).symm]
        exact hg r hr'.1
    | _ => simp [snapCmds, cmdArrayTys, baseArrayTys]
  | snapshot l md =>
    simp only [snapCmds, List.flatMap_append]
    rw [List.flatMap_eq_nil_iff.2 fun c hc => ?_, List.nil_append]
    · split <;> rfl
    · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hc; rfl
  | _ => simp [snapCmds]

theorem bodyArrayTys_snapBody {p : Procedure} {b : Body} (hok : SnapOK Γ p b) :
    bodyArrayTys (snapBody Γ p b) = bodyArrayTys b := by
  have hd : (snapDecls (snapReads Γ b (snapLabels b)) (entryVars Γ p) (ghostMono Γ p b)).flatMap
      cmdArrayTys = [] := by
    refine List.flatMap_eq_nil_iff.2 fun c hc => ?_
    simp only [snapDecls, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨r, hr, rfl⟩ | ⟨l, -, rfl⟩
    · obtain ⟨-, -, -, ⟨m, hm, -, -, hm'⟩, -⟩ :=
        readOK_spec (hok.reads r (List.mem_filter.1 hr).1)
      simp [cmdArrayTys, baseArrayTys, ghostMono_eq hm, hm']
    · rfl
  simp only [bodyArrayTys, snapBody, List.flatMap_cons, hd, List.nil_append, List.flatMap_map,
    List.flatMap_assoc, cmdArrayTys_snapCmds hok]

theorem arrayTysKept_S (hH : SnapHyps Γ) : ArrayTysKept Γ (Γ.procedures.map (snapProc Γ)) := by
  have hp : ∀ p ∈ Γ.procedures, procArrayTys (snapProc Γ p) = procArrayTys p := fun p hp => by
    unfold procArrayTys snapProc
    cases hb : p.body with
    | none => rfl
    | some b =>
      simp only [Option.map_some, Option.getD_some]
      split
      · rfl
      · rw [bodyArrayTys_snapBody (hH.snapOK hp b hb (Bool.eq_false_iff.2 ‹_›))]
  intro t
  simp only [arrayTys, List.flatMap_map]
  have : (Γ.procedures.flatMap fun a => procArrayTys (snapProc Γ a)) =
      Γ.procedures.flatMap procArrayTys := by
    rw [List.flatMap_def, List.flatMap_def, List.map_congr_left hp]
  rw [this]

end Ctx


/-! ## Names of the time stamps -/

section Names

theorem oldOf_of_labelOf {y : Core.CoreIdent} {r : String × Core.CoreIdent}
    (h : labelOf? y = some r) : oldOf? y = some (ghost r.1 r.2) := by
  obtain ⟨l, x⟩ := r
  rw [labelOf?_sound h, labelIdent_eq, oldOf?_oldIdent]

theorem ghostStr_of_oldOf {y x : Core.CoreIdent} (h : oldOf? y = some x) :
    ghostStr y.name = false := by
  rw [oldOf?_sound h]; exact ghostStr_oldIdent x

/-- A ghost name is no name of a time stamp. -/
theorem oldOf_of_ghost {y : Core.CoreIdent} (h : ghostStr y.name = true) : oldOf? y = none := by
  cases ho : oldOf? y with
  | none => rfl
  | some x => rw [ghostStr_of_oldOf ho] at h; cases h

theorem labelOf_of_oldOf {y : Core.CoreIdent} (h : oldOf? y = none) : labelOf? y = none := by
  cases hl : labelOf? y with
  | none => rfl
  | some r => rw [oldOf_of_labelOf hl] at h; cases h

/-- The stamps bind a name that is no name of a time stamp as the store does. -/
theorem bind_plain {T : Stamps} {σ : Store} {y : Core.CoreIdent} (h : oldOf? y = none) :
    T.bind σ y = σ y := by
  simp only [Stamps.bind, labelOf_of_oldOf h, h]

end Names

/-! ## The names a command binds -/

section Binds

/-- A base command binds the names it binds before, but the name an `init` declares. -/
theorem evalCmdE_isSome {Γ' : UnorderedProgram} {f : Fac} {σ σ' : Store}
    {c : Cmd CortexExpression} {evs : Trace Core.Expression}
    (h : EvalCmdE Core.Expression f σ (eraseCmd Γ' c) σ' evs) {x : Core.CoreIdent}
    (hi : ∀ t e md, c ≠ .init x t e md) : (σ' x).isSome = (σ x).isSome := by
  cases c with
  | init y t e md =>
    obtain ⟨v, hi', -⟩ := evalCmdE_init h
    have hxy : x ≠ y := fun he => hi t e md (he ▸ rfl)
    rw [(written_only (.inl hi')).2 x hxy]
  | set l e md =>
    cases l with
    | var y =>
      obtain ⟨v, hu, -⟩ := evalCmdE_set h
      by_cases hxy : x = y
      · subst hxy
        obtain ⟨⟨w, hw⟩, hs, -⟩ := hu.inv
        rw [hw, hs]; rfl
      · rw [(written_only (.inr hu)).2 x hxy]
    | _ => cases h; rfl
  | _ => cases h; rfl

/-- A call binds the names its caller binds. -/
theorem callProc_isSome {Γ' : UnorderedProgram} {s lhs n args md s₁ evs}
    (h : CallProc Γ' s lhs n args md s₁ evs) (x : Core.CoreIdent) :
    (s₁.env.store x).isSome = (s.env.store x).isSome := by
  cases h with
  | normal _ _ _ _ _ _ _ _ hgb _ hup =>
    obtain ⟨_, -, hg⟩ := hgb
    exact (updateStates_isSome hup x).trans (updateStates_isSome hg x)
  | raised _ _ _ _ _ _ _ hgb =>
    obtain ⟨_, -, hg⟩ := hgb
    exact updateStates_isSome hg x
  | abstract _ _ _ _ _ _ _ _ _ _ hgb _ hup =>
    obtain ⟨_, -, hg⟩ := hgb
    exact (updateStates_isSome hup x).trans (updateStates_isSome hg x)

theorem updateState_isSome {σ σ' : Store} {y : Core.CoreIdent} {v : SemValue}
    (h : UpdateState Core.Expression σ y v σ') (x : Core.CoreIdent) :
    (σ' x).isSome = (σ x).isSome := by
  obtain ⟨hs, rfl⟩ := CopyAssignedInputs.updateState_eq h
  by_cases hx : x = y
  · subst hx; simp [SemanticStore.update, hs]
  · simp [SemanticStore.update, hx]

/-- **A command binds the names its state binds**, but the heap variable and the name an `init`
declares. -/
theorem evalIRCmd_isSome {Γ' : UnorderedProgram} {s c s₁ evs} (h : EvalIRCmd Γ' s c s₁ evs)
    {x : Core.CoreIdent} (hx : x ≠ heapIdent) (hi : ∀ t e md, c ≠ .cmd (.init x t e md)) :
    (s₁.env.store x).isSome = (s.env.store x).isSome := by
  cases h with
  | baseState hb =>
    obtain ⟨σ', hb', rfl⟩ := evalCState_iff.1 hb
    exact evalCmdE_isSome hb' fun t e md he => hi t e md (he ▸ rfl)
  | baseHeap _ _ hb =>
    have := evalCmdE_isSome hb (x := x) fun t e md he => hi t e md (he ▸ rfl)
    simpa [CState.unview, CState.view, hx] using this
  | setLoc _ hl => rcases hl.state_eq with rfl | ⟨_, rfl⟩ <;> rfl
  | new _ _ _ _ hu => exact updateState_isSome hu x
  | instanceOf _ _ _ _ hu => exact updateState_isSome hu x
  | newArray _ _ _ _ _ _ _ hu => exact updateState_isSome hu x
  | readElem _ _ _ _ _ _ _ _ hu => exact updateState_isSome hu x
  | arrayLength _ _ _ _ hu => exact updateState_isSome hu x
  | instanceOfComponent _ _ _ _ hu => exact updateState_isSome hu x
  | call hc => exact callProc_isSome hc x
  | virtualCall _ _ hc => exact callProc_isSome hc x
  | _ => rfl

/-- A command keeps the names bound, but the heap variable. -/
theorem evalIRCmd_isSome_mono {Γ' : UnorderedProgram} {s c s₁ evs} (h : EvalIRCmd Γ' s c s₁ evs)
    {x : Core.CoreIdent} (hx : x ≠ heapIdent) (hs : (s.env.store x).isSome) :
    (s₁.env.store x).isSome := by
  by_cases hi : ∃ t e md, c = .cmd (.init x t e md)
  · obtain ⟨t, e, md, rfl⟩ := hi
    cases h with
    | baseState hb =>
      obtain ⟨σ', hb', rfl⟩ := evalCState_iff.1 hb
      obtain ⟨v, hi', -⟩ := evalCmdE_init hb'
      have hn : _ := match hi' with | .init hn _ _ => hn
      rw [hn] at hs; cases hs
    | baseHeap _ _ hb =>
      obtain ⟨v, hi', -⟩ := evalCmdE_init hb
      have hn : _ := match hi' with | .init hn _ _ => hn
      simp only [CState.view, hx, ↓reduceIte] at hn; rw [hn] at hs; cases hs
    | check hr => simp [eraseCmd, Cmd.readsHeap] at hr
  · simp only [not_exists] at hi
    rw [evalIRCmd_isSome h hx hi]; exact hs

/-- A command that is no snapshot keeps the time stamps. -/
theorem evalIRCmd_times {Γ' : UnorderedProgram} {s c s₁ evs} (h : EvalIRCmd Γ' s c s₁ evs)
    (hc : ∀ l md, c ≠ .snapshot l md) : s₁.times = s.times := by
  cases h with
  | baseState hb => obtain ⟨_, _, rfl⟩ := evalCState_iff.1 hb; rfl
  | setLoc _ hl => rcases hl.state_eq with rfl | ⟨_, rfl⟩ <;> rfl
  | call hc => cases hc <;> rfl
  | virtualCall _ _ hc => cases hc <;> rfl
  | snapshot => exact absurd rfl (hc _ _)
  | _ => rfl

/-- A base command keeps the exception. -/
theorem evalIRCmd_exn_cmd {Γ' : UnorderedProgram} {s s₁ evs} {k : Cmd CortexExpression}
    (h : EvalIRCmd Γ' s (.cmd k) s₁ evs) : s₁.exn = s.exn := by
  cases h with
  | baseState hb => obtain ⟨_, _, rfl⟩ := evalCState_iff.1 hb; rfl
  | setLoc _ hl => rcases hl.state_eq with rfl | ⟨_, rfl⟩ <;> rfl
  | _ => rfl

end Binds

/-! ## The commands of a body with snapshots -/

section Cmds

variable {Γ : UnorderedProgram} {p : Procedure} {b : Body}

/-- A fold whose steps keep a property keeps it. -/
theorem foldl_inv {α β : Type} (P : α → Prop) (f : α → β → α) :
    ∀ (l : List β) (a : α), P a → (∀ a, ∀ x ∈ l, P a → P (f a x)) → P (l.foldl f a)
  | [], _, h, _ => h
  | x :: l, a, h, hs => foldl_inv P f l _ (hs a x (.head _) h) fun a y hy => hs a y (.tail _ hy)

/-- The names of the list `m` are no ghosts. -/
abbrev NoGhostKeys (m : List (String × String)) : Prop := ∀ q ∈ m, ghostStr q.1 = false

theorem noGhostKeys_add {Γ' : UnorderedProgram} {m : List (String × String)}
    {x : Core.CoreIdent} {t : LTy} (hm : NoGhostKeys m) (hx : ghostStr x.name = false) :
    NoGhostKeys (addConstrainedVar Γ' m x t) := by
  unfold addConstrainedVar
  split
  · rintro q (_ | ⟨_, hq⟩)
    · exact hx
    · exact hm q hq
  · exact hm

theorem lookup_ghost {m : List (String × String)} (hm : NoGhostKeys m) {k : String}
    (hk : ghostStr k = true) : m.lookup k = none := by
  induction m with
  | nil => rfl
  | cons q m ih =>
    have hq := hm q (.head _)
    have hne : (k == q.1) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; rw [hk] at hq; cases hq
    simp only [List.lookup, hne]
    exact ih fun q' h => hm q' (.tail _ h)

/-- The facts of a check of a body with snapshots. -/
theorem cmdOK_check {ls : List String} {ent : List Core.CoreIdent}
    {rs : List (String × Core.CoreIdent)} {c : IRCmd} {e : Expr} (hc : checkCond? c = some e)
    (h : cmdOK Γ p ls ent rs c = true) :
    (∀ y ∈ cfvs Γ e, ∀ z ∈ baseNames y, ghostStr z.name = false) ∧
    (∀ q ∈ opaqueParts e, ∀ y ∈ cfvs Γ q, ∀ r, labelOf? y = some r → r.1 ∉ ls) ∧
    ∃ k, c = .cmd k ∧ cmdHasRead k Γ.sfReads = false := by
  rcases c with ⟨_ | _ | ⟨l, e', md⟩ | ⟨l, e', md⟩ | ⟨l, e', md⟩⟩ | _ <;>
    simp only [checkCond?, reduceCtorEq, Option.some.injEq] at hc
  all_goals
    subst hc
    simp only [cmdOK, checkCond?, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      Option.all_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨fun y hy z hz => by simpa using h1 y hy z hz, fun q hq y hy r hr => ?_, _, rfl, h3⟩
    have := h2 q hq y hy r hr
    simpa [List.contains_iff_mem] using this

/-- **The lowering of a command of a body with snapshots**: a command lowered to its checks, all
of which run as they are (`plainOK`), or a snapshot, a check or an `init` of a local read at a
snapshot, each its own checked commands. -/
theorem cmd_class (hok : SnapOK Γ p b) {lb : Label × LBlock} (hlb : lb ∈ b.cfg.blocks)
    {r : IRCmd} (hr : r ∈ lb.2.cmds) :
    (K Γ p b r = ck Γ p r ∧
      ∀ c ∈ ck Γ p r, plainOK Γ (snapLabels b) (entryVars Γ p) (snapReads Γ b (snapLabels b)) c) ∨
    (ck Γ p r = [r] ∧ ((∃ l md, r = .snapshot l md) ∨ (∃ e, checkCond? r = some e) ∨
      ∃ x t e md, r = .cmd (.init x t e md) ∧ x ∉ entryVars Γ p ∧
        (∃ q ∈ snapReads Γ b (snapLabels b), q.2 = x) ∧ (procVars Γ p).lookup x.name = none ∧
        plainOK Γ (snapLabels b) (x :: entryVars Γ p) (snapReads Γ b (snapLabels b)) r)) := by
  have h := hok.cmds lb hlb r hr
  cases r with
  | snapshot l md => exact .inr ⟨rfl, .inl ⟨l, md, rfl⟩⟩
  | cmd k =>
    cases k with
    | init x t e md =>
      simp only [cmdOK, checkCond?] at h
      split at h
      · next hx =>
        simp only [Bool.and_eq_true, Bool.not_eq_true',
          List.any_eq_true, beq_iff_eq] at hx
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
        refine .inr ⟨?_, .inr (.inr ⟨x, t, e, md, rfl, by simpa using hx.1, hx.2, h.1, h.2⟩)⟩
        cases e <;> simp [ck, checkedCmd, checkedBaseCmd, checkVar, havocCheck, h.1]
      · next hx =>
        refine .inl ⟨?_, List.all_eq_true.1 h⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', not_and,
          List.any_eq_true, beq_iff_eq, not_exists, not_and] at hx
        by_cases hxe : x ∈ entryVars Γ p
        · simp [K, snapCmds, hxe]
        · have hf : (snapReads Γ b (snapLabels b)).filter (·.2 == x) = [] :=
            List.filter_eq_nil_iff.2 fun q hq => by simpa using hx (by simpa using hxe) q hq
          simp [K, snapCmds, hxe, hf]
    | set l e md =>
      simp only [cmdOK, checkCond?] at h
      exact .inl ⟨by simp [K, snapCmds], List.all_eq_true.1 h⟩
    | assert l e md => exact .inr ⟨by simp [ck, checkedCmd, checkedBaseCmd], .inr (.inl ⟨e, rfl⟩)⟩
    | check l e md => exact .inr ⟨by simp [ck, checkedCmd, checkedBaseCmd], .inr (.inl ⟨e, rfl⟩)⟩
    | assume l e md => exact .inr ⟨by simp [ck, checkedCmd, checkedBaseCmd], .inr (.inl ⟨e, rfl⟩)⟩
    | cover l e md => exact .inr ⟨by simp [ck, checkedCmd, checkedBaseCmd], .inr (.inl ⟨e, rfl⟩)⟩
  | _ =>
    simp only [cmdOK, checkCond?] at h
    exact .inl ⟨by simp [K, snapCmds], List.all_eq_true.1 h⟩

/-- The names a body with snapshots declares are no ghosts. -/
theorem init_noGhost (hok : SnapOK Γ p b) {lb : Label × LBlock} (hlb : lb ∈ b.cfg.blocks)
    {x : Core.CoreIdent} {t : LTy} {e : ExprOrNondet CortexExpression} {md : MD}
    (hr : IRCmd.cmd (.init x t e md) ∈ lb.2.cmds) : ghostStr x.name = false := by
  have hp : ∀ {ls ent rs}, plainOK Γ ls ent rs (.cmd (.init x t e md)) = true →
      ghostStr x.name = false := fun h => by
    simp only [plainOK, Bool.and_eq_true, List.all_eq_true, assignedNames,
      List.mem_singleton, Bool.not_eq_true', forall_eq] at h
    exact h.2
  rcases cmd_class hok hlb hr with ⟨-, h⟩ | ⟨-, ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h, -, -, -, h'⟩⟩
  · exact hp (h _ (by cases e <;> simp [ck, checkedCmd, checkedBaseCmd]))
  · cases h
  · simp [checkCond?] at h
  · cases h; exact hp h'

/-- **A body with snapshots constrains no ghost.** -/
theorem procVars_ghost (hok : SnapOK Γ p b) (hb : p.body = some b) {k : String}
    (hk : ghostStr k = true) : (procVars Γ p).lookup k = none := by
  refine lookup_ghost (fun q hq => ?_) hk
  refine (?_ : NoGhostKeys (constrainedVars Γ (p.inputs ++ p.outputs) p.body)) q
    (List.mem_filter.1 hq).1
  rw [hb]
  simp only [constrainedVars]
  refine foldl_inv NoGhostKeys _ _ _ ?_ fun m lb hlb hm => ?_
  · refine foldl_inv NoGhostKeys _ _ _ nofun fun m xt hxt hm => noGhostKeys_add hm ?_
    exact hok.ent _ (by simp only [entryVars, List.mem_map]; exact ⟨xt, by simp [hxt], rfl⟩)
  · refine foldl_inv NoGhostKeys _ _ _ hm fun m c hc hm => ?_
    split
    · next x t e md => exact noGhostKeys_add hm (init_noGhost hok hlb hc)
    · exact hm

end Cmds

/-! ## The writes of the ghosts and the flags -/

section Writes

variable {Γ' : UnorderedProgram} {f : Fac}

/-- A value of a type without references is safe. -/
theorem safe_of_refFree {h v : SemValue} {m : LMonoTy} (hv : IsOfTy f v m)
    (hm : refFree m = true) : SafeRef f h v := by
  simp only [refFree, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hm
  exact safeRef_of_isOfTy hv hm.1.1 hm.1.2 hm.2

theorem isOfTy_ofBool (b : Bool) : IsOfTy f (SemValue.ofBool f.model.tcInterp b) .bool :=
  ⟨rfl, rfl⟩

theorem eval_xread {σ : Store} {x : Core.CoreIdent} {v : SemValue} (hx : σ x = some v)
    (hv : v.tc = f.model.tcInterp) :
    Core.Expression.eval f σ (eraseExpr Γ' (xread x)) = some v := by
  rw [erase_xread]; exact LExpr.denoteEval_fvar hx hv

theorem eval_boolE {σ : Store} (b : Bool) :
    Core.Expression.eval f σ (eraseExpr Γ' (boolE b)) =
      some (SemValue.ofBool f.model.tcInterp b) := by
  simp only [boolE, eraseExpr, LocExpr.lower]; exact LExpr.denoteEval_boolConst


/-- An `init` of an unbound `y` with a value of its type, safe, that `e` evaluates to. -/
theorem init_step (hvar : WellFormedSemanticEvalVar (P := Core.Expression) f) {t : CState}
    (hf : t.env.factory = f) {y : Core.CoreIdent} {m : LMonoTy} {e : Expr} {md : MD}
    {v : SemValue} (hy : t.env.store y = none)
    (he : Core.Expression.eval f t.env.store (eraseExpr Γ' e) = some v) (hv : IsOfTy f v m)
    (hm : eraseMono Γ' m = m) (hs : SafeRef f t.heap v)
    (hr : cmdHasRead (Cmd.init y (.forAll [] m) (.det e) md : Cmd CortexExpression) Γ'.sfReads =
      false) :
    EvalIRCmd Γ' t (.cmd (.init y (.forAll [] m) (.det e) md))
      { t with env := { t.env with store := t.env.store.update y v } } [] := by
  subst hf
  refine EvalIRCmd.base ?_ ?_ (fun _ _ _ h => nomatch h) rfl (.inl hr)
  · simp only [eraseCmd, eraseTy, eraseRhs, hm]
    exact .eval_init he (CopyAssignedInputs.initState_update v hy) hv hvar
  · intro z w hz hzn
    by_cases hzy : z = y
    · subst hzy; simp only [SemanticStore.update, ↓reduceIte, Option.some.injEq] at hz
      exact hz ▸ hs
    · simp only [SemanticStore.update, hzy, ↓reduceIte] at hz; exact absurd hz hzn

/-- A `set` of a bound `y` to a value of the type of its value, safe, that `e` evaluates to. -/
theorem set_step (hvar : WellFormedSemanticEvalVar (P := Core.Expression) f) {t : CState}
    (hf : t.env.factory = f) {y : Core.CoreIdent} {e : Expr} {md : MD} {v : SemValue}
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) f t.env.store y v)
    (he : Core.Expression.eval f t.env.store (eraseExpr Γ' e) = some v) (hs : SafeRef f t.heap v)
    (hr : cmdHasRead (Cmd.set (.var y) (.det e) md : Cmd CortexExpression) Γ'.sfReads = false) :
    EvalIRCmd Γ' t (.cmd (.set (.var y) (.det e) md))
      { t with env := { t.env with store := t.env.store.update y v } } [] := by
  subst hf
  obtain ⟨w, -, hw, -, -⟩ := id hst
  refine EvalIRCmd.base ?_ ?_ (NoLocWrite.setVar _ _ _) rfl (.inl hr)
  · exact .eval_set he (CopyAssignedInputs.updateState_update v hw) hst hvar
  · intro z u hz hzn
    by_cases hzy : z = y
    · subst hzy; simp only [SemanticStore.update, ↓reduceIte, Option.some.injEq] at hz
      exact hz ▸ hs
    · simp only [SemanticStore.update, hzy, ↓reduceIte] at hz; exact absurd hz hzn

/-- **A run of writes of distinct names**, each a command that steps from every store that agrees
with the first off those names and holds the first's value at its own name: the store after them
agrees with the first off the names and holds each written value. -/
theorem runWrites {g : CFG Label IBlock} {lb : Label} {rest : List IRCmd}
    {tr : TransferCmd Label CortexExpression} :
    ∀ (ws : List (IRCmd × Core.CoreIdent × SemValue)) (s : CState), s.exn = none →
      (ws.map (·.2.1)).Nodup →
      (∀ w ∈ ws, ∀ σ : Store, (∀ y, y ∉ ws.map (·.2.1) → σ y = s.env.store y) →
        σ w.2.1 = s.env.store w.2.1 →
        EvalIRCmd Γ' { s with env := { s.env with store := σ } } w.1
          { s with env := { s.env with store := σ.update w.2.1 w.2.2 } } []) →
      ∃ σ' : Store, (∀ y, y ∉ ws.map (·.2.1) → σ' y = s.env.store y) ∧
        (∀ w ∈ ws, σ' w.2.1 = some w.2.2) ∧
        ReflTransTrace (StepCortex Γ' (EvalIRCmd Γ'))
          (.inBlock g lb (ws.map (·.1) ++ rest) tr s) []
          (.inBlock g lb rest tr { s with env := { s.env with store := σ' } })
  | [], s, _, _, _ => ⟨s.env.store, fun _ _ => rfl, nofun, .refl _⟩
  | w :: ws, s, hs, hnd, hw => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    let s₁ : CState := { s with env := { s.env with store := s.env.store.update w.2.1 w.2.2 } }
    have h₁ := hw w (.head _) s.env.store (fun _ _ => rfl) rfl
    obtain ⟨σ', hk, hv, htr⟩ := runWrites (g := g) (lb := lb) (rest := rest) (tr := tr) ws s₁ hs
      hnd.2 fun w' hw' σ hσ hσw => hw w' (.tail _ hw') σ (fun y hy => by
        simp only [List.map_cons, List.mem_cons, not_or] at hy
        rw [hσ y hy.2]; simp [s₁, SemanticStore.update, hy.1])
        (by
          have hne : w'.2.1 ≠ w.2.1 := fun he => hnd.1 (he ▸ List.mem_map_of_mem hw')
          rw [hσw]; simp [s₁, SemanticStore.update, hne])
    refine ⟨σ', fun y hy => ?_, fun w' hw' => ?_, .step _ _ _ _ _ (stepCmd h₁ rfl hs) htr⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at hy
      rw [hk y hy.2]; simp [s₁, SemanticStore.update, hy.1]
    · rcases List.mem_cons.1 hw' with rfl | hw'
      · rw [hk _ hnd.1]; simp [s₁, SemanticStore.update]
      · exact hv w' hw'

end Writes

/-! ## The checks of a body with snapshots -/

section Checks

variable {Γ : UnorderedProgram} {p : Procedure} {b : Body} {f : Fac}

/-- The store of a check of the state `s` (`CState.checkStore`). -/
abbrev BS (s : CState) : Store := s.times.bind (heapStore s.env.store s.heap)

theorem isOldIdent_of_oldOf {y x : Core.CoreIdent} (h : oldOf? y = some x) :
    y.isOldIdent = true := by
  rw [oldOf?_sound h]
  simp [Core.CoreIdent.isOldIdent, oldIdent_toList, Core.CoreIdent.oldStr]

theorem oldOf_of_isOldIdent {y : Core.CoreIdent} (h : y.isOldIdent = false) : oldOf? y = none := by
  cases ho : oldOf? y with
  | none => rfl
  | some x => rw [isOldIdent_of_oldOf ho] at h; cases h

theorem readOK_old {ent : List Core.CoreIdent} {r : String × Core.CoreIdent}
    (h : readOK Γ p b ent r = true) : oldOf? r.2 = none := by
  simp only [readOK, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact oldOf_of_isOldIdent h.1.1.1.2

theorem name_ne_heap {x : Core.CoreIdent} (hx : x ≠ heapIdent) : x.name ≠ readHeapVar := by
  obtain ⟨n, ⟨⟩⟩ := x
  intro h; apply hx; simp only [readHeapVar] at h; subst h; rfl

theorem heapStore_ne {σ : Store} {h : SemValue} {y : Core.CoreIdent} (hy : y.name ≠ readHeapVar) :
    heapStore σ h y = σ y := by
  simp [heapStore, hy]

theorem ghost_name_ne_heap (l : String) (x : Core.CoreIdent) : (ghost l x).name ≠ readHeapVar :=
  fun h => by
    have := ghostStr_ghost l x
    rw [h] at this; exact absurd this (by decide)

theorem flag_name_ne_heap (l : String) : (flag l).name ≠ readHeapVar := by
  rw [flag_eq]; exact ghost_name_ne_heap l _

theorem nameOK_iff {ls : List String} {y : Core.CoreIdent} :
    nameOK ls y = true ↔ (∀ z ∈ baseNames y, ghostStr z.name = false) ∧
      ∀ r, labelOf? y = some r → r.1 ∉ ls := by
  unfold nameOK
  cases labelOf? y <;> simp

/-- **Agreeing states bind a name that reads no ghost and no snapshot label alike** in the store of
a check. -/
theorem bindAg {ls : List String} {s t : CState} (h : SnapAg ls s t) {y : Core.CoreIdent}
    (hy : nameOK ls y = true) : BS t y = BS s y := by
  obtain ⟨hg, hl⟩ := nameOK_iff.1 hy
  have hσ : ∀ z, ghostStr z.name = false →
      heapStore t.env.store t.heap z = heapStore s.env.store s.heap z := fun z hz => by
    simp only [heapStore, h.store z (not_GH.2 hz), h.heap]
  unfold BS Stamps.bind
  cases hlb : labelOf? y with
  | some r =>
    obtain ⟨l, x⟩ := r
    have hr := hl _ hlb
    simp only [h.tsnap l, h.ssnap l hr]
    exact hσ _ (hg _ (by simp [baseNames, hlb]))
  | none =>
    cases ho : oldOf? y with
    | some x =>
      simp only [EntryVals.read, h.entry]
      rw [hσ x (hg x (by simp [baseNames, hlb, ho]))]
    | none => exact hσ y (hg y (by simp [baseNames, hlb, ho]))

theorem sort_of_isOfTy {v : SemValue} {m : LMonoTy} (hv : IsOfTy f v m) :
    v.sort = m.substTyVars refTyVarVal := by
  have ht : m = v.sort.toMonoTy := by
    simpa [IsOfTy, HasVal.valueOfTy, LTy.toMonoType?] using hv.2
  rw [ht, LSort.toMonoTy_substTyVars]

/-- The guarded read of `x` at `l` reads the ghost when the flag holds, `x` otherwise. -/
theorem eval_guardT {σ : Store} {l : String} {x : Core.CoreIdent} {c : Bool} {vg vx : SemValue}
    {m : LMonoTy} (hfl : σ (flag l) = some (SemValue.ofBool f.model.tcInterp c))
    (hg : σ (ghost l x) = some vg) (hx : σ x = some vx) (hvg : IsOfTy f vg m)
    (hvx : IsOfTy f vx m) :
    Core.Expression.eval f σ (guardT l x) = some (if c then vg else vx) :=
  (LExpr.denoteEval_ite_iff (T := Core.CoreLParams) (M := f)).2 ⟨c, vg, vx,
    LExpr.denoteEval_fvar (T := Core.CoreLParams) hfl rfl,
    LExpr.denoteEval_fvar (T := Core.CoreLParams) hg hvg.1,
    LExpr.denoteEval_fvar (T := Core.CoreLParams) hx hvx.1,
    by rw [sort_of_isOfTy hvg, sort_of_isOfTy hvx], rfl⟩

/-- The labels of the reads at snapshots are snapshot labels. -/
theorem snapReads_label {ls : List String} {r : String × Core.CoreIdent}
    (hr : r ∈ snapReads Γ b ls) : r.1 ∈ ls := by
  simp only [snapReads, List.mem_eraseDups, List.mem_filter, List.contains_iff_mem] at hr
  exact hr.2

/-- A read at a snapshot label in a check of the body is a read at a snapshot. -/
theorem mem_snapReads {ls : List String} {lb : Label × LBlock} (hlb : lb ∈ b.cfg.blocks)
    {c : IRCmd} (hc : c ∈ lb.2.cmds) {e : Expr} (he : checkCond? c = some e)
    {y : Core.CoreIdent} (hy : y ∈ cfvs Γ e) {r : String × Core.CoreIdent}
    (hr : labelOf? y = some r) (hl : r.1 ∈ ls) : r ∈ snapReads Γ b ls := by
  simp only [snapReads, List.mem_eraseDups, List.mem_filter, List.mem_filterMap,
    List.mem_flatMap, List.contains_iff_mem]
  exact ⟨⟨y, ⟨e, ⟨lb, hlb, c, hc, he⟩, hy⟩, hr⟩, hl⟩

theorem mem_cfvs {e : Expr} {y : Core.CoreIdent} {ty : Option LMonoTy}
    (h : (y, ty) ∈ (eraseExpr Γ e).freeVars) : y ∈ cfvs Γ e := by
  simp only [cfvs, HasFvars.getFvars]; rw [Lambda.getVars_eq_freeVars_idents]
  exact List.mem_map.2 ⟨_, h, rfl⟩

/-- **The guarded reads of a check read what the check reads**: in the stores of a check of states
that simulate each other (`SnapSt`), the erasure of the renamed condition has the value of the
erasure of the condition. -/
theorem checkEval (hok : SnapOK Γ p b) {s t : CState} (hst : SnapSt Γ p b s t)
    (ht : TypedStore f (declAnn Γ p b) s.env.store) (hf : s.env.factory = f)
    {lb : Label × LBlock} (hlb : lb ∈ b.cfg.blocks) {c : IRCmd} (hc : c ∈ lb.2.cmds) {e : Expr}
    (he : checkCond? c = some e) :
    Core.Expression.eval f (BS t)
        (eraseExpr Γ (renameLabels (snapReads Γ b (snapLabels b)) e)) =
      Core.Expression.eval f (BS s) (eraseExpr Γ e) := by
  obtain ⟨hgh, hop, -⟩ := cmdOK_check he (hok.cmds lb hlb c hc)

  have hlk : ∀ y, lookG (snapReads Γ b (snapLabels b)) y = none ∨ ∃ r ∈ (snapReads Γ b (snapLabels b)), labelOf? y = some r ∧
      lookG (snapReads Γ b (snapLabels b)) y = some (guardT r.1 r.2) := fun y => by
    cases hy : labelOf? y with
    | none => exact .inl (by simp [lookG, hy])
    | some r =>
      by_cases hr : r ∈ (snapReads Γ b (snapLabels b))
      · exact .inr ⟨r, hr, rfl, by simp [lookG, hy, hr]⟩
      · exact .inl (by simp [lookG, hy, hr])
  rw [erase_renameLabels Γ (snapReads Γ b (snapLabels b)) e fun q hq y hy => by
    rcases hlk y with h | ⟨r, hr, hy', -⟩
    · exact h
    · exact absurd (snapReads_label hr) (hop q hq y hy r hy')]
  have hrest : ∀ y ty, (y, ty) ∈ (eraseExpr Γ e).freeVars → lookG (snapReads Γ b (snapLabels b)) y = none →
      BS t y = BS s y := fun y ty hy hn => by
    refine bindAg hst.toSnapAg (nameOK_iff.2 ⟨hgh y (mem_cfvs hy), fun r hr hl => ?_⟩)
    have := mem_snapReads hlb hc he (mem_cfvs hy) hr hl
    simp [lookG, hr, this] at hn
  -- the value of a read at a snapshot, and the value of its variable
  have hval : ∀ r ∈ (snapReads Γ b (snapLabels b)), ∀ y, labelOf? y = some r →
      (BS s y = none → s.env.store r.2 = none) ∧
      ((BS s y).isSome → Core.Expression.eval f (BS t) (guardT r.1 r.2) = BS s y) := by
    intro r hr y hy
    obtain ⟨hn, hh, hgx, ⟨m, hm, -, -, -⟩, -⟩ := readOK_spec (hok.reads r hr)
    have hold := readOK_old (hok.reads r hr)
    have hxh := name_ne_heap hh
    have hBt : ∀ z, oldOf? z = none → z.name ≠ readHeapVar → BS t z = t.env.store z :=
      fun z ho hz => by simp only [BS, bind_plain ho, heapStore_ne hz]
    have htx : BS t r.2 = s.env.store r.2 := by
      rw [hBt _ hold hxh, hst.store r.2 (not_GH.2 hgx)]
    have htf := hBt (flag r.1) (oldOf_of_ghost (ghostStr_flag _)) (flag_name_ne_heap _)
    have htg := hBt (ghost r.1 r.2) (oldOf_of_ghost (ghostStr_ghost _ _)) (ghost_name_ne_heap _ _)
    have hBs : BS s y = match s.times.snapshots r.1 with
        | some E => E.read (heapStore s.env.store s.heap) r.2
        | none => heapStore s.env.store s.heap r.2 := by
      obtain ⟨l, x⟩ := r; simp only [BS, Stamps.bind, hy]; rfl
    have hfl := hst.flag r hr
    rw [hf] at hfl
    have hty : ∀ v, s.env.store r.2 = some v → IsOfTy f v m := fun v hv => ht _ v m hv hm
    have hgty : ∀ v, t.env.store (ghost r.1 r.2) = some v → IsOfTy f v m := fun v hv => by
      have := hst.gty r hr v hv; rwa [ghostMono_eq hm, hf] at this
    cases hE : s.times.snapshots r.1 with
    | some E =>
      obtain ⟨hgE, hsx⟩ := hst.taken r hr E hE
      obtain ⟨vx, hvx⟩ := Option.isSome_iff_exists.1 hsx
      have hgb := hst.gbound r hr
      rw [hvx] at hgb
      obtain ⟨vg, hvg⟩ := Option.isSome_iff_exists.1 hgb
      have hEx : E.store r.2 = some vg := hgE.symm.trans hvg
      have hBs' : BS s y = some vg := by rw [hBs, hE]; simp [EntryVals.read, hh, hEx]
      rw [hBs']
      refine ⟨fun h => (by cases h), fun _ => ?_⟩
      rw [hE] at hfl
      have := eval_guardT (c := true) (htf.trans hfl) (htg.trans hvg) (htx.trans hvx)
        (hgty vg hvg) (hty vx hvx)
      simpa using this
    | none =>
      have hBs' : BS s y = s.env.store r.2 := by rw [hBs, hE, heapStore_ne hxh]
      rw [hBs']
      refine ⟨id, fun hsx => ?_⟩
      obtain ⟨vx, hvx⟩ := Option.isSome_iff_exists.1 hsx
      have hgb := hst.gbound r hr
      rw [hvx] at hgb
      obtain ⟨vg, hvg⟩ := Option.isSome_iff_exists.1 hgb
      rw [hE] at hfl
      have := eval_guardT (c := false) (htf.trans hfl) (htg.trans hvg) (htx.trans hvx)
        (hgty vg hvg) (hty vx hvx)
      simpa [hvx] using this
  by_cases hall : ∀ y ty, (y, ty) ∈ (eraseExpr Γ e).freeVars → (lookG (snapReads Γ b (snapLabels b)) y).isSome →
      (BS s y).isSome
  · refine LExpr.denoteEval_substFvarsBy_of_denoteEval _ _ (fun y ty g hy hg => ?_)
      (fun y ty hy hn => hrest y ty hy hn)
    rcases hlk y with h | ⟨r, hr, hyr, hg'⟩
    · rw [h] at hg; cases hg
    · rw [hg'] at hg; cases hg
      have hs := hall y ty hy (by rw [hg']; rfl)
      exact ⟨hs, (hval r hr y hyr).2 hs⟩
  · have hex : ∃ y ty, (y, ty) ∈ (eraseExpr Γ e).freeVars ∧
        (lookG (snapReads Γ b (snapLabels b)) y).isSome ∧ BS s y = none := by
      refine Classical.byContradiction fun hne => hall fun y ty hy hs => ?_
      cases hb : BS s y with
      | none => exact absurd ⟨y, ty, hy, hs, hb⟩ hne
      | some _ => rfl
    obtain ⟨y, ty, hy, hsome, hnone⟩ := hex
    rcases hlk y with h | ⟨r, hr, hyr, hg'⟩
    · rw [h] at hsome; cases hsome
    have hsx := (hval r hr y hyr).1 hnone
    have hl : Core.Expression.eval f (BS s) (eraseExpr Γ e) = none := by
      cases hv : Core.Expression.eval f (BS s) (eraseExpr Γ e) with
      | none => rfl
      | some v =>
        obtain ⟨w, hw, -⟩ := LExpr.denoteEval_defines hv y (by
          rw [Lambda.getVars_eq_freeVars_idents]; exact List.mem_map.2 ⟨_, hy, rfl⟩)
        rw [hnone] at hw; cases hw
    rw [hl]
    cases hv : Core.Expression.eval f (BS t) ((eraseExpr Γ e).substFvarsBy (lookG (snapReads Γ b (snapLabels b)))) with
    | none => rfl
    | some v =>
      have hmem := (LExpr.mem_freeVars_substFvarsBy_of hy).2 _ hg' (r.2, none) (by
        simp [guardT])
      obtain ⟨w, hw, -⟩ := LExpr.denoteEval_defines hv r.2 (by
        rw [Lambda.getVars_eq_freeVars_idents]; exact List.mem_map.2 ⟨_, hmem, rfl⟩)
      obtain ⟨-, hh, hgx, -⟩ := readOK_spec (hok.reads r hr)
      have : BS t r.2 = none := by
        simp only [BS, bind_plain (readOK_old (hok.reads r hr)), heapStore_ne (name_ne_heap hh),
          hst.store r.2 (not_GH.2 hgx), hsx]
      rw [this] at hw; cases hw

end Checks

/-! ## The step of a check -/

section CheckStep

variable {Γ : UnorderedProgram} {p : Procedure} {b : Body} {f : Fac}

/-- `renameLabels` reads no location that the expression does not read. -/
theorem hasRead_renameLabels (rs : List (String × Core.CoreIdent)) (rd : ReadsOf) :
    ∀ e : LocExpr, LocExpr.hasRead (renameLabels rs e) .current rd =
      LocExpr.hasRead e .current rd
  | .read m (.var n) ty => by
    unfold renameLabels
    cases labelOf? n with
    | none => rfl
    | some r =>
      by_cases hr : r ∈ rs <;> simp [hr, guardedRead, xread, LocExpr.hasRead, Location.hasRead]
  | .app m g e => by
    simp only [renameLabels, LocExpr.hasRead, hasRead_renameLabels rs rd g,
      hasRead_renameLabels rs rd e]
  | .eq m a c => by
    simp only [renameLabels, LocExpr.hasRead, hasRead_renameLabels rs rd a,
      hasRead_renameLabels rs rd c]
  | .ite m c a e => by
    simp only [renameLabels, LocExpr.hasRead, hasRead_renameLabels rs rd c,
      hasRead_renameLabels rs rd a, hasRead_renameLabels rs rd e]
  | .const .. | .op .. | .bvar .. | .abs .. | .quant .. | .read _ (.field ..) _
  | .read _ (.elem ..) _ | .read _ (.stateAt ..) _ => rfl

/-- A condition that reads neither `$heap` nor an `old` name has the same value in the store of a
check. -/
theorem eval_bind_plain {σ : Store} {T : Stamps} {h : SemValue} {E : Core.Expression.Expr}
    (hr : (HasFvars.getFvars (P := Core.Expression) E).any
      (fun x => x.name == readHeapVar || Core.CoreIdent.isOldIdent x) = false) :
    Core.Expression.eval f σ E = Core.Expression.eval f (T.bind (heapStore σ h)) E :=
  LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun x _ hx => by
    have hx' : x ∈ HasFvars.getFvars (P := Core.Expression) E := by
      simp only [HasFvars.getFvars]; rw [Lambda.getVars_eq_freeVars_idents]
      exact List.mem_map.2 ⟨_, hx, rfl⟩
    have := List.any_eq_false.1 hr x hx'
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at this
    rw [bind_plain (oldOf_of_isOldIdent (Bool.eq_false_iff.2 this.2)), heapStore_ne this.1]

theorem checkCond_event (k : EventKind) (l : String) (e : Expr) (md : MD) :
    checkCond? (.cmd (.event k l e md)) = some e := by cases k <;> rfl

theorem eraseCmd_event (Γ' : UnorderedProgram) (k : EventKind) (l : String) (e : Expr) (md : MD) :
    eraseCmd Γ' (.event k l e md) = .event k l (eraseExpr Γ' e) (MetaData.toCore md) := by
  cases k <;> rfl

theorem readsHeap_event (k : EventKind) (l : String) (E : Core.Expression.Expr)
    (md : MetaData Core.Expression) :
    (Cmd.event k l E md).readsHeap = (HasFvars.getFvars (P := Core.Expression) E).any
      (fun x => x.name == readHeapVar || Core.CoreIdent.isOldIdent x) := by
  cases k <;> rfl

/-- A check runs in every store, with the event of its condition there. -/
theorem evalCmdE_event (k : EventKind) (l : String) (E : Core.Expression.Expr)
    (md : MetaData Core.Expression) (σ : Store) :
    EvalCmdE Core.Expression f σ (.event k l E md) σ
      (Cmd.emittedEvents (P := Core.Expression) (.event k l E md) f σ) := by
  cases k
  · exact .eval_assert
  · exact .eval_check
  · exact .eval_assume
  · exact .eval_cover

/-- A check runs only as `evalCmdE_event`. -/
theorem evalCmdE_event_inv {k : EventKind} {l : String} {E : Core.Expression.Expr}
    {md : MetaData Core.Expression} {σ σ' : Store} {evs : Trace Core.Expression}
    (h : EvalCmdE Core.Expression f σ (.event k l E md) σ' evs) :
    σ' = σ ∧ evs = Cmd.emittedEvents (P := Core.Expression) (.event k l E md) f σ := by
  cases k <;> cases h <;> exact ⟨rfl, rfl⟩

/-- The events of a check with conditions of the same value are related. -/
theorem evRel_event (k : EventKind) (l : String) {E E' : Core.Expression.Expr}
    (md : MetaData Core.Expression) {σ σ' : Store}
    (h : Core.Expression.eval f σ' E' = Core.Expression.eval f σ E) :
    EvRel (Cmd.emittedEvents (P := Core.Expression) (.event k l E md) f σ)
      (Cmd.emittedEvents (P := Core.Expression) (.event k l E' md) f σ') := by
  cases k
  · exact .cons ⟨rfl, rfl, rfl, h⟩ (.cons ⟨rfl, rfl, rfl, h⟩ .nil)
  all_goals exact .cons ⟨rfl, rfl, rfl, h⟩ .nil

/-- **A check of a body with snapshots is simulated by its renaming**: it keeps the state, and the
renamed check runs in the simulating state with an event of the same value. -/
theorem check_step (hok : SnapOK Γ p b) {s t : CState} (hst : SnapSt Γ p b s t)
    (ht : TypedStore f (declAnn Γ p b) s.env.store) (hf : s.env.factory = f)
    {lb : Label × LBlock} (hlb : lb ∈ b.cfg.blocks) {c : IRCmd} (hc : c ∈ lb.2.cmds) {e : Expr}
    (he : checkCond? c = some e) {s₁ : CState} {evs : Trace Core.Expression}
    (h : EvalIRCmd Γ s c s₁ evs) :
    s₁ = s ∧ ∃ c' evs', K Γ p b c = [c'] ∧ EvalIRCmd (withS Γ) t c' t evs' ∧ EvRel evs evs' := by
  have hce := checkEval hok hst ht hf hlb hc he
  obtain ⟨-, -, k, rfl, hk⟩ := cmdOK_check he (hok.cmds lb hlb c hc)
  have hfac : t.env.factory = s.env.factory := hst.factory
  rcases k with ⟨x, t', e'', md⟩ | ⟨l', e'', md⟩ | ⟨k, l, e', md⟩
  · cases he
  · cases he
  rw [checkCond_event, Option.some.injEq] at he
  subst he
  have hK : K Γ p b (.cmd (.event k l e' md)) =
      [.cmd (.event k l (renameLabels (snapReads Γ b (snapLabels b)) e') md)] := by
    cases k <;> simp [K, snapCmds, ck, checkedCmd, checkedBaseCmd]
  have hrd : cmdHasRead (Cmd.event k l (renameLabels (snapReads Γ b (snapLabels b)) e') md)
      (withS Γ).sfReads = false := by
    rw [UnorderedProgram.sfReads_congr (Γ₁ := withS Γ) (Γ₂ := Γ) rfl
      (binderTags_congr eraseMono_procs rfl) (quantRange_congr eraseMono_procs rfl rfl rfl)]
    cases k <;> simpa [cmdHasRead, hasRead_renameLabels] using hk
  obtain ⟨σS, hσS, rfl, rfl⟩ : ∃ σS, Core.Expression.eval f σS (eraseExpr Γ e') =
      Core.Expression.eval f (BS s) (eraseExpr Γ e') ∧
      evs = Cmd.emittedEvents (P := Core.Expression)
        (.event k l (eraseExpr Γ e') (MetaData.toCore md)) s.env.factory σS ∧ s₁ = s := by
    cases h with
    | baseState hev _ hr =>
      obtain ⟨_, hb, rfl⟩ := evalCState_iff.1 hev
      rw [eraseCmd_event] at hb hr
      rw [readsHeap_event] at hr
      obtain ⟨rfl, rfl⟩ := evalCmdE_event_inv hb
      exact ⟨_, eval_bind_plain hr, rfl, rfl⟩
    | check hr hev =>
      rw [eraseCmd_event] at hev
      obtain ⟨-, rfl⟩ := evalCmdE_event_inv hev
      exact ⟨_, rfl, rfl, rfl⟩
    | baseHeap hr => rw [hk] at hr; cases hr
  by_cases htr : (eraseCmd (withS Γ)
      (.event k l (renameLabels (snapReads Γ b (snapLabels b)) e') md)).readsHeap = true
  · refine ⟨rfl, _, _, hK, .check htr (by rw [eraseCmd_event]; exact evalCmdE_event _ _ _ _ _),
      ?_⟩
    rw [← hfac]
    refine evRel_event k l _ ?_
    rw [eraseExpr_procs, hfac, hf, hσS]; exact hce
  · refine ⟨rfl, _, _, hK, EvalIRCmd.base (by rw [eraseCmd_event]; exact evalCmdE_event _ _ _ _ _)
      (fun _ _ h hn => absurd h hn) (fun _ _ _ h => nomatch h) (Bool.eq_false_iff.2 htr)
      (.inl hrd), ?_⟩
    rw [← hfac]
    refine evRel_event k l _ ?_
    rw [eraseExpr_procs, hfac, hf, hσS, ← hce]
    rw [eraseCmd_event, readsHeap_event, eraseExpr_procs] at htr
    exact eval_bind_plain (Bool.eq_false_iff.2 htr)

end CheckStep

end -- public section

end Cortex.LowerOld
