/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerOld
public import Strata.Languages.Cortex.TrivialPassesCorrect
public import Strata.Languages.Cortex.EntryReadsCorrect
import all Strata.Languages.Cortex.LowerOld
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.AST
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.Location
import all Strata.Languages.Cortex.Pipeline
import Strata.Languages.Cortex.LowerOldProps
import Strata.Languages.Cortex.OldLoc
import Strata.Languages.Core.IdentifiersProps
import Strata.Languages.Core.ExpressionsProps
import Strata.Languages.Cortex.SemanticsProps
import Strata.Languages.Cortex.LangDefProps
import Strata.Util.ListUtilsProps
import Strata.DL.Lambda.LExprWFProps
import all Strata.DL.Lambda.LExpr

/-! # Correctness of `LowerOld.pass`

`LowerOld.pass` applies `renameIf` to the conditions of the checks, of the contracts and of the
loop invariants of every procedure (`renameProc`). `renameIf` keeps the erasure of an expression
(`eraseExpr_renameIf`), and the relation reads a check only through its erasure: a check whose
erasure reads neither `$heap` nor an `old` name reads no location, so its rule
does not depend on how its condition is written. A run of the input is therefore a run of the
output from configurations whose commands are the same up to the conditions of their checks
(`CRel`), with the same events, by mutual induction over commands, calls and bodies (`runs_ren`).

## Key theorems

- `eraseExpr_renameIf`: `renameIf` keeps the erasure.
- `lowerOld_overapproximates`: the pass trace-overapproximates its input, up to equal traces and
  equal environments.
-/

namespace Cortex.LowerOld

open Imperative Lambda Strata.Logic Imperative.Specification.Transform Cortex.Sem
open CopyAssignedInputs (SameCond EvRel)

public section

/-- **`renameIf` keeps the erasure** of an expression. -/
theorem eraseExpr_renameIf (Γ : UnorderedProgram) (e : LocExpr) :
    eraseExpr Γ (renameIf Γ e) = eraseExpr Γ e := by
  unfold renameIf
  split
  · exact LocExpr.lower_renameStamps Γ e .current ‹_›
  · rfl

end -- public section

/-! ## Checks -/

/-- A check whose erasure reads neither `$heap` nor an `old` name reads no location that is not
a variable. -/
private theorem event_hasRead {Γ : UnorderedProgram} {k : EventKind} {l : String} {e : Expr}
    {md : MD} (hrh : (eraseCmd Γ (.event k l e md)).readsHeap = false) :
    cmdHasRead (.event k l e md) Γ.sfReads = false := by
  have hrh' : (HasFvars.getFvars (P := Core.Expression) (eraseExpr Γ e)).any
      (fun x => x.name == readHeapVar || Core.CoreIdent.isOldIdent x) = false := by
    cases k <;> exact hrh
  have hr : cmdHasRead (.event k l e md) Γ.sfReads = LocExpr.hasRead e .current Γ.sfReads := by
    cases k <;> rfl
  rw [hr, ← Bool.not_eq_true]
  intro hr
  obtain ⟨x, hx, hsx⟩ := LocExpr.stateName_mem_hfvs_of_hasRead_rd Γ.sfReads_readsHeap e
    .current hr
  obtain ⟨t, ht⟩ := LocExpr.hfvs_freeVars_lower Γ e x hx
  simp only [List.any_eq_false] at hrh'
  exact absurd (StateName.readsHeap hsx) (hrh' x (by
    simp only [eraseExpr, HasFvars.getFvars]
    rw [Lambda.getVars_eq_freeVars_idents]
    exact List.mem_map.2 ⟨_, ht, rfl⟩))

/-- `c'` is `c`, or a check that is the check `c` with a condition related by `Q`. -/
private def CmdRel (Q : Expr → Expr → Prop) (c c' : IRCmd) : Prop :=
  c' = c ∨ ∃ k l e e' md, c = .cmd (.event k l e md) ∧ c' = .cmd (.event k l e' md) ∧ Q e e'

/-- The condition `e'` has the erasure of `e` in `Γ`. -/
private abbrev SameErase (Γ : UnorderedProgram) (e e' : Expr) : Prop :=
  eraseExpr Γ e' = eraseExpr Γ e

/-- A check runs as the check with a condition of the same erasure does, in a program with other
procedures. -/
private theorem event_sim {Γ : UnorderedProgram} {ps : List Procedure} {k : EventKind}
    {l : String} {e e' : Expr} {md : MD} (he : eraseExpr Γ e' = eraseExpr Γ e) {s s' : CState}
    {evs : Trace Core.Expression} (h : EvalIRCmd Γ s (.cmd (.event k l e md)) s' evs) :
    EvalIRCmd { Γ with procedures := ps } s (.cmd (.event k l e' md)) s' evs := by
  have he' : eraseCmd { Γ with procedures := ps } (.event k l e' md) =
      eraseCmd Γ (.event k l e md) := by
    rw [eraseCmd_procs]; cases k <;> simp only [eraseCmd, he]
  cases h with
  | baseState hev hw hrh _ _ =>
    exact .baseState (he' ▸ hev) hw (he' ▸ hrh) (fun _ _ _ h => nomatch h)
      (.inl (event_hasRead (he' ▸ hrh)))
  | check hrh hev => exact .check (he' ▸ hrh) (he' ▸ hev)
  | baseHeap hr _ _ _ _ hrh => exact absurd hr (by rw [event_hasRead hrh]; nofun)

/-- `renameCheck r` relates every command to its image, for an `r` that relates every
condition to its image by `Q`. -/
private theorem cmdRel_renameCheck {Q : Expr → Expr → Prop} {r : Expr → Expr}
    (hr : ∀ e, Q e (r e)) (c : IRCmd) : CmdRel Q c (renameCheck r c) := by
  rcases c with ⟨_ | _ | ⟨k, l, e, md⟩⟩ <;> try exact .inl rfl
  exact .inr ⟨k, l, e, r e, md, rfl, by simp only [renameCheck], hr e⟩

/-- The commands of the block `b'` are those of `b` up to the conditions of their checks
(`CmdRel`), and its transfer, handlers and `throws` clause are those of `b`. -/
private def BRel (Q : Expr → Expr → Prop) (b b' : IBlock) : Prop :=
  List.Rel₂ (CmdRel Q) b.cmds b'.cmds ∧ b'.transfer = b.transfer ∧ b'.handlers = b.handlers ∧
    b'.throws = b.throws

/-- Each block of `g` has a block related by `BRel` of the same label in `g'`. -/
private def GRel (Q : Expr → Expr → Prop) (g g' : CFG Label IBlock) : Prop :=
  ∀ t blk, g.blocks.lookup t = some blk → ∃ blk', g'.blocks.lookup t = some blk' ∧ BRel Q blk blk'

/-- Configurations of related CFGs (`GRel`), with related remaining commands (`CmdRel`) and the
same label, transfer and state. -/
private inductive CRel (Q : Expr → Expr → Prop) : CConfig → CConfig → Prop
  | atBlock {g g' t s} : GRel Q g g' → CRel Q (.atBlock g t s) (.atBlock g' t s)
  | inBlock {g g' t cs cs' tr s} : GRel Q g g' → List.Rel₂ (CmdRel Q) cs cs' →
      CRel Q (.inBlock g t cs tr s) (.inBlock g' t cs' tr s)
  | returned {s} : CRel Q (.returned s) (.returned s)
  | raised {s v} : CRel Q (.raised s v) (.raised s v)

/-- Every configuration is related to itself. -/
private theorem CRel.refl (Q : Expr → Expr → Prop) : ∀ c, CRel Q c c
  | .atBlock .. => .atBlock fun _ blk h => ⟨blk, h, List.Rel₂.refl (fun _ => .inl rfl) _, rfl, rfl,
      rfl⟩
  | .inBlock .. => .inBlock (fun _ blk h => ⟨blk, h, List.Rel₂.refl (fun _ => .inl rfl) _, rfl,
      rfl, rfl⟩) (List.Rel₂.refl (fun _ => .inl rfl) _)
  | .returned _ => .returned
  | .raised _ _ => .raised

/-! ## The procedures -/

section Sim

variable {Γ : UnorderedProgram} {g : Procedure → Expr → Expr}

/-- The program `Γ` with the procedures renamed by `renameProc g`. -/
private abbrev withG (Γ : UnorderedProgram) (g : Procedure → Expr → Expr) : UnorderedProgram :=
  { Γ with procedures := Γ.procedures.map (fun p => renameProc (g p) p) }

/-- The procedure of a name in the renamed program is the renamed procedure of that name. -/
private theorem findProcedure_G (n : ProcName) :
    (withG Γ g).findProcedure? n = (Γ.findProcedure? n).map (fun p => renameProc (g p) p) := by
  simp only [UnorderedProgram.findProcedure?, List.find?_map]; rfl

/-- The renaming keeps the constrained parameters of every procedure. -/
private theorem procConstrained_G : procConstrained (withG Γ g) = procConstrained Γ := by
  funext q
  simp only [procConstrained, ← List.map_reverse, List.find?_map]
  rw [show ((fun p => p.name == q) ∘ fun p => renameProc (g p) p) = fun p => p.name == q from rfl]
  cases Γ.procedures.reverse.find? (·.name == q) <;> rfl

/-- A renamed procedure is abstract exactly when the procedure is. -/
private theorem isAbstract_G (p : Procedure) : (renameProc (g p) p).isAbstract = p.isAbstract := by
  unfold renameProc Procedure.isAbstract; cases p.body <;> rfl

/-- Renaming a check keeps the array types a command mentions. -/
private theorem cmdArrayTys_renameCheck (r : Expr → Expr) (c : IRCmd) :
    cmdArrayTys (renameCheck r c) = cmdArrayTys c := by
  rcases c with ⟨_ | _ | _⟩ <;> rfl

/-- The renamed procedures mention the array types the procedures mention. -/
private theorem arrayTysKept_G :
    ArrayTysKept Γ (Γ.procedures.map (fun p => renameProc (g p) p)) := by
  have hp : ∀ p, procArrayTys (renameProc (g p) p) = procArrayTys p := fun p => by
    unfold procArrayTys renameProc
    cases p.body with
    | none => rfl
    | some b =>
      simp only [Option.map_some, Option.getD_some, bodyArrayTys, renameBody, List.flatMap_map,
        cmdArrayTys_renameCheck]
  intro t
  simp only [arrayTys, List.flatMap_map, hp]

/-- The exceptions a command may raise are those in the renamed program. -/
private theorem raiseSummary_G (c : IRCmd) : raiseSummary (withG Γ g) c = raiseSummary Γ c := by
  have hs : ∀ q, raiseSummary.callSummary (withG Γ g) q = raiseSummary.callSummary Γ q :=
      fun q => by
    simp only [raiseSummary.callSummary, findProcedure_G]
    cases Γ.findProcedure? q <;> rfl
  cases c <;> simp only [raiseSummary, hs]

/-- The step function of `constrainedVars` on a command is that on the command renamed. -/
private theorem constrainedVars_G (r : Expr → Expr) (Γ' : UnorderedProgram)
    (ps : List (Core.Expression.Ident × LTy)) (o : Option Body) :
    constrainedVars Γ' ps (o.map (renameBody r)) = constrainedVars Γ' ps o := by
  cases o with
  | none => rfl
  | some b =>
    simp only [constrainedVars, Option.map_some, renameBody, List.foldl_map]
    congr 1
    funext m lb
    congr 1
    funext m c
    rcases c with ⟨_ | _ | _⟩ <;> rfl

/-- The constrained variables of a renamed procedure are those of the procedure. -/
private theorem procVars_G (Γ' : UnorderedProgram) (p : Procedure) :
    procVars Γ' (renameProc (g p) p) = procVars Γ' p := by
  simp only [procVars, renameProc, constrainedVars_G]

/-- The exit checks of a renamed procedure are those of the procedure. -/
private theorem exitChecks_G (Γ' : UnorderedProgram) (p : Procedure) :
    exitChecks Γ' (renameProc (g p) p) = exitChecks Γ' p := by
  simp only [exitChecks, renameProc, constrainedVars_G]; rfl

/-- The entry checks of a renamed procedure are those of the procedure. -/
private theorem entryChecks_G (Γ' : UnorderedProgram) (p : Procedure) :
    entryChecks Γ' (renameProc (g p) p) = entryChecks Γ' p := by
  simp only [entryChecks, renameProc, constrainedVars_G]

/-- The checks around a command are related to those around the command renamed. -/
private theorem checkedCmd_rel {Q : Expr → Expr → Prop} {r : Expr → Expr} (hr : ∀ e, Q e (r e))
    (vars : List (String × String)) (c : IRCmd) :
    List.Rel₂ (CmdRel Q) (checkedCmd Γ vars c) (checkedCmd Γ vars (renameCheck r c)) := by
  rcases cmdRel_renameCheck hr c with h | ⟨k, l, e, e', md, rfl, h, he⟩
  · rw [h]; exact List.Rel₂.refl (fun _ => .inl rfl) _
  · rw [h]
    have hc : ∀ e, checkedCmd Γ vars (.cmd (.event k l e md)) = [.cmd (.event k l e md)] := by
      intro e; cases k <;> rfl
    rw [hc, hc]
    exact .cons (.inr ⟨k, l, e, e', md, rfl, rfl, he⟩) .nil

/-- The CFG of a renamed body is related to the CFG of the body. -/
private theorem frCfg_G {Q : Expr → Expr → Prop} {p : Procedure} (hg : ∀ e, Q e (g p e))
    (b : Body) : GRel Q ((procFrame Γ p b).cfg Γ)
      ((procFrame (withG Γ g) (renameProc (g p) p) (renameBody (g p) b)).cfg (withG Γ g)) := by
  intro t blk hl
  obtain ⟨b₀, hb₀, rfl⟩ := lookup_frCfg.1 hl
  have hl' : List.lookup t (renameBody (g p) b).cfg.blocks =
      some { b₀ with cmds := b₀.cmds.map (renameCheck (g p)) } := by
    have h := List.lookup_map_snd_map
      (fun _ (blk : LBlock) => { blk with cmds := blk.cmds.map (renameCheck (g p)) }) t
      b.cfg.blocks
    rw [show (procFrame Γ p b).body = b from rfl] at hb₀
    rw [hb₀] at h
    exact h
  refine ⟨_, lookup_frCfg.2 ⟨_, hl', rfl⟩, ?_, rfl, rfl, rfl⟩
  simp only [Fr.blockCmds, procFrame, procVars_G, exitChecks_G, checkedCmd_procs procConstrained_G,
    List.flatMap_map]
  exact (List.Rel₂.flatMap (fun c _ h => h ▸ checkedCmd_rel hg _ c)
    (List.Rel₂.refl (fun _ => rfl) _)).append
    (List.Rel₂.refl (fun _ => .inl rfl) _)


/-! ## Events of the contracts -/

/-- The events of the preconditions of a renamed procedure are those of the procedure. -/
private theorem requiresEvents_G {p : Procedure} (hg : ∀ e, eraseExpr Γ (g p e) = eraseExpr Γ e)
    (md : MD) (f : Fac) (σ : Store) :
    requiresEvents (withG Γ g) (renameProc (g p) p) md f σ = requiresEvents Γ p md f σ := by
  rw [requiresEvents_procs]
  simp only [requiresEvents, renameProc, List.map_map, Function.comp_def, hg]; rfl

/-- The events of the postconditions of a renamed procedure are those of the procedure. -/
private theorem ensuresEvents_G {p : Procedure} (hg : ∀ e, eraseExpr Γ (g p e) = eraseExpr Γ e)
    (ins outs : List Core.Expression.Ident) (σ₀ : Store) (s : CState) :
    ensuresEvents (withG Γ g) (renameProc (g p) p).ensures ins outs σ₀ s =
      ensuresEvents Γ p.ensures ins outs σ₀ s := by
  rw [ensuresEvents_procs]
  simp only [ensuresEvents, postEventsAt, renameProc, List.filter_map, List.map_map,
    Function.comp_def, hg]

/-- The assumed postconditions of a renamed abstract procedure have the events of those
of the procedure. -/
private theorem assumeEnsuresEvents_G {p : Procedure}
    (hg : ∀ e, eraseExpr Γ (g p e) = eraseExpr Γ e) (f : Fac) (σ₀ : Store) (h₀ : SemValue)
    (σ₁ : Store) :
    assumeEnsuresEvents (withG Γ g) (renameProc (g p) p) f σ₀ h₀ σ₁ =
      assumeEnsuresEvents Γ p f σ₀ h₀ σ₁ := by
  rw [assumeEnsuresEvents_procs]
  simp only [assumeEnsuresEvents, postEventsAt, renameProc, List.map_map, Function.comp_def, hg]

/-- A call of a renamed procedure that passes the same globals binds the same callee store. -/
private theorem callFrame_G {p : Procedure}
    (hcg : callGlobals Γ (renameProc (g p) p) = callGlobals Γ p)
    (f : Fac) (σ : Store) : CallFrame (withG Γ g) f σ (renameProc (g p) p) = CallFrame Γ f σ p := by
  rw [callFrame_procs]
  funext args lhs σ₀
  simp only [CallFrame, hcg]; rfl

/-- A call of a renamed procedure that passes the same globals copies back the same
globals. -/
private theorem globalsBack_G {p : Procedure}
    (hcg : callGlobals Γ (renameProc (g p) p) = callGlobals Γ p) (f : Fac) :
    GlobalsBack (withG Γ g) f (renameProc (g p) p) = GlobalsBack Γ f p := by
  funext σ σE σ'
  simp only [GlobalsBack, show callGlobals (withG Γ g) (renameProc (g p) p) =
    callGlobals Γ (renameProc (g p) p) from rfl, hcg]

/-- The events of an escaping exception of related commands are the same. -/
private theorem uncaughtEvents_G {Q : Expr → Expr → Prop} {c c' : IRCmd} (h : CmdRel Q c c')
    (f : Fac) (σ : Store) :
    uncaughtEvents (withG Γ g) f σ c' = uncaughtEvents Γ f σ c := by
  rcases h with rfl | ⟨k, l, e, e', md, rfl, rfl, -⟩
  · simp only [uncaughtEvents, raiseSummary_G]
  · cases k <;> rfl


/-- **Runs of the program with the procedures renamed by `renameProc g`**, for a `g` that keeps
the erasure and a renaming that keeps the globals each call passes. A command runs as each related
command does (`CmdRel`), a call and a body as in the renamed program, and a run from a
configuration as from each related one (`CRel`), to a related configuration, with the same
events. By mutual induction over commands, calls and bodies. -/
private theorem runs_ren (hg : ∀ p e, eraseExpr Γ (g p e) = eraseExpr Γ e)
    (hcg : ∀ p ∈ Γ.procedures, callGlobals Γ (renameProc (g p) p) = callGlobals Γ p)
    {c c' : CConfig} {evs : Trace Core.Expression}
    (h : ReflTransTrace (StepCortex Γ (EvalIRCmd Γ)) c evs c') :
    ∀ d, CRel (SameErase Γ) c d → ∃ d',
      ReflTransTrace (StepCortex (withG Γ g) (EvalIRCmd (withG Γ g))) d evs d'
      ∧ CRel (SameErase Γ) c' d' := by
  have hpc := procConstrained_G (Γ := Γ) (g := g)
  have harr := arrayTysKept_G (Γ := Γ) (g := g)
  have hiso : ∀ n, ((withG Γ g).findProcedure? n).isSome = (Γ.findProcedure? n).isSome :=
    fun n => by simp only [findProcedure_G, Option.isSome_map]
  have hfp : ∀ {n p}, Γ.findProcedure? n = some p →
      (withG Γ g).findProcedure? n = some (renameProc (g p) p) := fun h => by
    simp only [findProcedure_G, h, Option.map_some]
  have hmem : ∀ {n p}, Γ.findProcedure? n = some p → p ∈ Γ.procedures :=
    fun h => List.mem_of_find?_eq_some h
  have hce := checkEvents_procs (Γ := Γ) (ps := Γ.procedures.map (fun p => renameProc (g p) p))
  have hent : ∀ p, entryChecks (withG Γ g) (renameProc (g p) p) = entryChecks Γ p := fun p => by
    rw [entryChecks_G]; rfl
  have hnu : ∀ {n : ProcName} {p : Procedure} {f : Fac} {σ : Store},
      (n = nullableValueName → ∀ pre ∈ p.requires, pre.free = false →
        Core.Expression.eval f σ (eraseExpr Γ pre.cond) ≠
          some (HasBool.ffVal (P := Core.Expression) f)) →
      (n = nullableValueName → ∀ pre ∈ (renameProc (g p) p).requires, pre.free = false →
        Core.Expression.eval f σ (eraseExpr (withG Γ g) pre.cond) ≠
          some (HasBool.ffVal (P := Core.Expression) f)) := fun hn hn' pre hpre hfr => by
    obtain ⟨pre₀, hp₀, rfl⟩ := List.mem_map.1 hpre
    rw [eraseExpr_procs, hg]
    exact hn hn' pre₀ hp₀ hfr
  have hbody : ∀ {p b}, p.body = some b → (renameProc (g p) p).body = some (renameBody (g p) b) :=
    fun {p _} hb => by simp only [renameProc, hb, Option.map_some]
  refine (EvalIRCmd.rec_1
    (motive_1 := fun s c s' evs _ => ∀ c', CmdRel (SameErase Γ) c c' →
      EvalIRCmd (withG Γ g) s c' s' evs)
    (motive_2 := fun s lhs n args md s' evs _ => CallProc (withG Γ g) s lhs n args md s' evs)
    (motive_3 := fun p s₀ evs r _ => RunBody (withG Γ g) (renameProc (g p) p) s₀ evs r)
    (motive_4 := fun c evs c' _ => ∀ d, CRel (SameErase Γ) c d → ∃ d',
      ReflTransTrace (StepCortex (withG Γ g) (EvalIRCmd (withG Γ g))) d evs d' ∧
        CRel (SameErase Γ) c' d')
    (motive_5 := fun c evs c' _ => ∀ d, CRel (SameErase Γ) c d → ∃ d',
      StepCortex (withG Γ g) (EvalIRCmd (withG Γ g)) d evs d' ∧ CRel (SameErase Γ) c' d')
    (motive_6 := fun c evs c' _ => ∀ d, CRel (SameErase Γ) c d → ∃ d',
      StepCortex (withG Γ g) (EvalIRCmd (withG Γ g)) d evs d' ∧ CRel (SameErase Γ) c' d')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ h)
  · intro s c s' evs hev hw hr hn hh c' hc
    rcases hc with rfl | ⟨k, l, e, e', md, ⟨⟩, rfl, he⟩
    · exact .baseState (by rw [eraseCmd_procs]; exact hev) hw
        (by rw [eraseCmd_procs]; exact hr) hn (by rw [sfReads_procs]; exact hh)
    · exact event_sim he (.baseState hev hw hr hn hh)
  · intro s c σ evs hr hev c' hc
    rcases hc with rfl | ⟨k, l, e, e', md, ⟨⟩, rfl, he⟩
    · exact .check (by rw [eraseCmd_procs]; exact hr) (by rw [eraseCmd_procs]; exact hev)
    · exact event_sim he (.check hr hev)
  · intro s c σ' evs hc hn hev hw hl hr c' hc'
    rcases hc' with rfl | ⟨k, l, e, e', md, ⟨⟩, rfl, he⟩
    · exact .baseHeap (by rw [sfReads_procs]; exact hc) hn (by rw [eraseCmd_procs]; exact hev) hw hl
        (by rw [eraseCmd_procs]; exact hr)
    · exact event_sim he (.baseHeap hc hn hev hw hl hr)
  · rintro s loc rhs md s' hn hl c' (rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩)
    exact .setLoc hn (EvalCLoc.congr ceval_procs.symm rfl fieldMonoTy_procs.symm
      checkedConstraint_procs.symm hn hl)
  · rintro s x ty inits md cd v h₁ h' σ' hc hn hw hv hu hov c' (rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩)
    exact .new hc hn (by rw [newWrites_procs, listedFields_procs]; exact hw) hv hu
      (by rw [objConstrained_procs]; exact hov)
  · rintro s x obj ty md v mty b σ' hm ho htt hv hu c' (rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩)
    exact .instanceOf hm (by rw [ceval_procs]; exact ho) (by rw [typeTest_procs]; exact htt) hv hu
  · rintro s x ety len md t n v h' σ' hty hat hinh hl hint hnew hv hu c'
      (rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩)
    rw [← negLenEvents_procs (Γ := Γ) (ps := Γ.procedures.map (fun p => renameProc (g p) p))]
    exact .newArray hty ((harr _).2 hat) (by rw [elemInhabited_procs]; exact hinh)
      (by rw [ceval_procs]; exact hl) hint (by rw [newArr_procs harr]; exact hnew) hv hu
  · rintro s x arr idx ety md a i t w σ' ha hal hi hint hty hat hw hv hu c'
      (rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩)
    rw [← boundsEvents_procs (Γ := Γ) (ps := Γ.procedures.map (fun p => renameProc (g p) p))]
    exact .readElem (by rw [ceval_procs]; exact ha) hal (by rw [ceval_procs]; exact hi) hint hty
      ((harr _).2 hat) (by rw [eraseMono_procs]; exact hw) hv hu
  · rintro s arr idx rhs ety md a i w t h' ha hal hi hint hw hs hty hat hwt hwr c'
      (rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩)
    rw [← boundsEvents_procs (Γ := Γ) (ps := Γ.procedures.map (fun p => renameProc (g p) p)), ← hce,
      ← checkOf_procs (Γ := Γ) (ps := Γ.procedures.map (fun p => renameProc (g p) p))]
    exact .writeElem (by rw [ceval_procs]; exact ha) hal (by rw [ceval_procs]; exact hi) hint
      (by rw [ceval_procs]; exact hw) hs hty ((harr _).2 hat) (by rw [eraseMono_procs]; exact hwt)
      (by rw [eraseMono_procs]; exact hwr)
  · rintro s x arr md a n σ' ha hal hn hv hu c' (rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩)
    exact .arrayLength (by rw [ceval_procs]; exact ha) hal hn hv hu
  · rintro s x obj arr md v a b σ' ho ha hct hv hu c' (rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩)
    exact .instanceOfComponent (by rw [ceval_procs]; exact ho) (by rw [ceval_procs]; exact ha)
      (by rw [componentTest_procs]; exact hct) hv hu
  · rintro s e md v ho hs c' (rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩)
    exact .throw (by rw [ceval_procs]; exact ho) hs
  · rintro s l md c' (rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩)
    exact .snapshot
  · rintro s lhs n args md s' evs _ ih c' (rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩)
    exact .call ih
  · rintro s lhs owner meth r rs md v t s' evs ho hd _ ih c' (rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩)
    have hpre : callPreChecks (withG Γ g) = callPreChecks Γ := by
      funext q args md; simp only [callPreChecks]; rw [hpc]; rfl
    have h' := EvalIRCmd.virtualCall (Γ := withG Γ g) (by rw [ceval_procs]; exact ho) hd
      (by rw [dispatch_procs hiso]; exact ih)
    rwa [stateCheckEvents_procs, hpre] at h'
  · intro s lhs n args md p σ₀ evs sE outs σG σ' hfp' habs' hcf hs₀ hnu' hrb hnd hrd hgb hrel hup
      ih
    have hc := hcg p (hmem hfp')
    have h' := CallProc.normal (Γ := withG Γ g) (md := md) (p := renameProc (g p) p) (hfp hfp')
      (by rw [isAbstract_G]; exact habs') (by rw [callFrame_G hc]; exact hcf) hs₀ (hnu hnu') ih
      hnd hrd (by rw [globalsBack_G hc]; exact hgb) hrel hup
    rwa [requiresEvents_G (hg p), hent, hce, ensuresEvents_G (hg p)] at h'
  · intro s lhs n args md p σ₀ evs sE v σG hfp' habs' hcf hs₀ hnu' _ hnd hgb ih
    have hc := hcg p (hmem hfp')
    have h' := CallProc.raised (Γ := withG Γ g) (md := md) (p := renameProc (g p) p) (hfp hfp')
      (by rw [isAbstract_G]; exact habs') (by rw [callFrame_G hc]; exact hcf) hs₀ (hnu hnu') ih
      hnd (by rw [globalsBack_G hc]; exact hgb)
    rwa [requiresEvents_G (hg p), hent, hce] at h'
  · intro s lhs n args md p σ₀ σ₁ outs σG σ' h' hfp' habs' hcf hs₀ hhav hh hgr hs₁ hnd hrd hgb hrel
      hup
    have hc := hcg p (hmem hfp')
    have h'' := CallProc.abstract (Γ := withG Γ g) (md := md) (p := renameProc (g p) p) (hfp hfp')
      (by rw [isAbstract_G]; exact habs') (by rw [callFrame_G hc]; exact hcf) hs₀ hhav hh
      (by rw [cortexGrows_procs harr]; exact hgr) hs₁ hnd hrd (by rw [globalsBack_G hc]; exact hgb)
      hrel hup
    rwa [requiresEvents_G (hg p), hent, hce, assumeEnsuresEvents_G (hg p)] at h''
  · intro p b s₀ evs sE hb _ ih
    obtain ⟨d', h', hd'⟩ := ih _ (.atBlock (frCfg_G (hg p) b))
    cases hd'
    exact .returned (hbody hb) h'
  · intro p b s₀ evs sE v hb _ ih
    obtain ⟨d', h', hd'⟩ := ih _ (.atBlock (frCfg_G (hg p) b))
    cases hd'
    exact .raised (hbody hb) h'
  · exact fun c d hd => ⟨d, .refl d, hd⟩
  · intro x e y r z _ _ ih ih' d hd
    obtain ⟨d₁, h₁, hd₁⟩ := ih d hd
    obtain ⟨d₂, h₂, hd₂⟩ := ih' d₁ hd₁
    exact ⟨d₂, .step _ _ _ _ _ h₁ h₂, hd₂⟩
  · exact fun _ ih => ih
  · intro cfg t c cs tr s s' v evs ty h blk _ hx hty hl hhf hst ih d hd
    rcases hd with _ | ⟨hgr, _ | ⟨hc, hcs⟩⟩
    obtain ⟨blk', hl', hcs', -, hh', -⟩ := hgr t blk hl
    refine ⟨_, .cmd_caught (ih _ hc) hx hty hl' ?_ hst, .atBlock hgr⟩
    rw [handlerFor_procs]; simp only [IBlock.handlerFor?, hh']; exact hhf
  · intro cfg t c cs tr s s' v evs ty th blk _ hx hty hl hhf hth ih d hd
    rcases hd with _ | ⟨hgr, _ | ⟨hc, hcs⟩⟩
    obtain ⟨blk', hl', hcs', -, hh', ht'⟩ := hgr t blk hl
    refine ⟨_, .cmd_uncaught_throws (ih _ hc) hx hty hl' ?_ (ht'.trans hth), .raised⟩
    rw [handlerFor_procs]; simp only [IBlock.handlerFor?, hh']; exact hhf
  · intro cfg t c cs tr s s' v evs ty blk _ hx hty hl hhf hth ih d hd
    rcases hd with _ | ⟨hgr, _ | ⟨hc, hcs⟩⟩
    obtain ⟨blk', hl', hcs', -, hh', ht'⟩ := hgr t blk hl
    refine ⟨_, ?_, .returned⟩
    rw [← uncaughtEvents_G (g := g) hc]
    exact .cmd_uncaught_nothrows (ih _ hc) hx hty hl'
      (by rw [handlerFor_procs]; simp only [IBlock.handlerFor?, hh']; exact hhf) (ht'.trans hth)
  · intro cfg t lhs args md cs tr s p a n x ty pre y w σ' hfp' hin' ha hn hpre hun hl hst hsafe hu
      d hd
    rcases hd with _ | ⟨hgr, _ | ⟨rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩, hcs⟩⟩
    refine ⟨_, ?_, .inBlock hgr hcs⟩
    rw [show unwrapEvent Γ s.env.factory x n pre md = unwrapEvent (withG Γ g) s.env.factory x n
      { pre with cond := g p pre.cond } md by simp only [unwrapEvent, eraseExpr_procs, hg]; rfl]
    exact .unwrapNull (hfp hfp') hin' ha (by rw [ceval_procs]; exact hn)
      (List.mem_map_of_mem (f := fun pre => { pre with cond := g p pre.cond }) hpre)
      (by simp only [UnwrapFails, eraseExpr_procs, hg] at hun ⊢; exact hun) hl hst hsafe hu
  · intro cfg t f m b hl d hd
    rcases hd with ⟨hgr⟩
    obtain ⟨b', hl', hcs, htr, -, -⟩ := hgr t b hl
    refine ⟨_, .base (.fetch hl'), ?_⟩
    show CRel (SameErase Γ) (.inBlock cfg t b.cmds b.transfer _)
      (.inBlock _ t b'.cmds b'.transfer _)
    rw [htr]; exact .inBlock hgr hcs
  · intro cfg t c cs tr f m m' evs _ ih d hd
    rcases hd with _ | ⟨hgr, _ | ⟨hc, hcs⟩⟩
    exact ⟨_, .base (.step_cmd (ih _ hc)), .inBlock hgr hcs⟩
  · intro cfg t c lt lf md f m hcond d hd
    rcases hd with _ | ⟨hgr, _ | _⟩
    exact ⟨_, .base (.goto_true (by simp only [cortexGuard, ceval_procs]; exact hcond)),
      .atBlock hgr⟩
  · intro cfg t c lt lf md f m hcond d hd
    rcases hd with _ | ⟨hgr, _ | _⟩
    exact ⟨_, .base (.goto_false (by simp only [cortexGuard, ceval_procs]; exact hcond)),
      .atBlock hgr⟩
  · intro cfg t lt lf md f m d hd
    rcases hd with _ | ⟨hgr, _ | _⟩
    exact ⟨_, .base .nondet_true, .atBlock hgr⟩
  · intro cfg t lt lf md f m d hd
    rcases hd with _ | ⟨hgr, _ | _⟩
    exact ⟨_, .base .nondet_false, .atBlock hgr⟩
  · intro cfg t md f m d hd
    rcases hd with _ | ⟨hgr, _ | _⟩
    exact ⟨_, .base .finish, .returned⟩


/-- The handler table of a renamed body is well formed as that of the body is: the renaming keeps
the labels of the blocks and the handlers. -/
private theorem checkHandlers_G (r : Expr → Expr) (Γ' : UnorderedProgram) (b : Body) :
    (renameBody r b).checkHandlers Γ' = b.checkHandlers Γ' := by
  simp only [Body.checkHandlers, CFG.labels, renameBody, List.map_map]; rfl

/-- The initial-environment well-formedness of a run carries over to the program with the
procedures renamed by `renameProc g`, which keeps their parameters and the handlers of their
bodies. -/
private theorem initEnvWF_G {params : Core.Logic.InitEnvWFParams} {fr : Frame}
    {ρ : Imperative.Env Core.Expression} (h : CortexInitEnvWF Γ params fr ρ) :
    CortexInitEnvWF (withG Γ g) params fr ρ where
  toWellFormedSemanticEval := h.toWellFormedSemanticEval
  storeWellDefined := h.storeWellDefined
  refTag := refTag_procs arrayTysKept_G h.refTag
  heapApi := heapApi_procs arrayTysKept_G h.heapApi
  procsWF p hp b hb := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 hb
    rw [checkHandlers_procs, checkHandlers_G]
    exact h.procsWF q hq b' hb'
  entryHandlers := h.entryHandlers
  entryReadsDefined := h.entryReadsDefined
  entryDeclaredUndefined := h.entryDeclaredUndefined
  globalsTyped := by rw [eraseTy_procs]; exact h.globalsTyped
  paramsTyped p hp xt hx v hv := by
    rw [findProcedure_G] at hp
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
    rw [eraseTy_procs]
    exact h.paramsTyped q hq xt hx v hv
  inputsBound := Frame.inputsBound_of (st := fr) rfl (fun p hp => by
    rw [findProcedure_G] at hp
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact ⟨q, hq, rfl⟩) (fun _ h => h) h.inputsBound
  entryHeap := h.entryHeap
  entryRefsBound p hp hin x hx := by
    rw [findProcedure_G] at hp
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
    have hr : refInputs (withG Γ g) (renameProc (g q) q) = refInputs Γ q := by
      simp only [refInputs, safeMono?, eraseTy_procs]; rfl
    exact h.entryRefsBound q hq hin x (hr ▸ hx)
  reservedFresh := h.reservedFresh

end Sim

public section

/-- **`LowerOld.pass` trace-overapproximates its input**, with equal traces and equal
environments: from the same initial environment, every run of `Γ` from an entry has a run of the
output from the same entry with the same events, and a run that ends has one that ends in the
same environment; the initial environment is well formed for the output. The pass renames the
time binders of the checks, the contracts and the loop invariants, which keeps their erasure, and
it refuses a renaming that changes the globals a call passes. -/
theorem lowerOld_overapproximates {Γ : UnorderedProgram} {q : Program}
    (h : pass.run (.unordered Γ) = .ok q) (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTracesUptoWhen (· = ·) (· = ·) (· = ·)
      (EventLang.cortex (.unordered Γ)) (EventLang.cortex q) some (fun _ => True)
      params params := by
  simp only [pass, Pass.onUnordered, run] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hcr
  cases h
  let Γc := (Program.unordered Γ).ctx
  let g := fun (_ : Procedure) => renameIf Γ
  have hcr' : ∀ p ∈ Γ.procedures, (renameProc (g p) p).contractReads (Γ.globals.map (·.1.name)) =
      p.contractReads (Γ.globals.map (·.1.name)) := by
    simpa only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, beq_iff_eq] using hcr
  have hg : ∀ p e, eraseExpr Γc (g p e) = eraseExpr Γc e := fun _ e => by
    rw [EntryReads.eraseExpr_ctx]; exact eraseExpr_renameIf Γ e
  have hcg : ∀ p ∈ Γc.procedures, callGlobals Γc (renameProc (g p) p) = callGlobals Γc p :=
    fun p hp => by
      simp only [callGlobals, contractGlobals, renameProc, Option.isNone_map]
      rw [show Γc.globals = Γ.globals from rfl, ← hcr' p hp]; rfl
  intro st st' hT _ ρ₀ ρ₀' hρ hwf
  cases hT
  cases hρ
  have hcfg : st.frame.entryCfg (withG Γc g) ρ₀ = st.frame.entryCfg Γc ρ₀ := by
    simp only [Frame.entryCfg, Frame.toFr, Frame.procOf, findProcedure_G]
    rw [frCfg_procs (Γ := Γc) procConstrained_G]
    cases Γc.findProcedure? st.frame.proc <;> rfl
  have hrun : ∀ {τ d}, (EventLang.cortex (.unordered Γ)).traceStar
      ((EventLang.cortex (.unordered Γ)).stmtCfg st ρ₀) τ d →
      ∃ d', (EventLang.cortex (.unordered (withG Γ g))).traceStar
        ((EventLang.cortex (.unordered (withG Γ g))).stmtCfg st ρ₀) τ d' ∧
        ∀ ρ, d = .done ρ → d' = .done ρ := by
    intro τ d htr
    rcases StepProc.run_cases htr with ⟨c', rfl, h'⟩ | ⟨s, evs₁, rfl, h', rfl⟩
    · obtain ⟨d', htr', -⟩ := runs_ren hg hcg h' _ (CRel.refl _ _)
      rw [← hcfg] at htr'
      exact ⟨_, StepProc.run_running htr', fun _ h => ProcConfig.noConfusion h⟩
    · obtain ⟨d', htr', hd'⟩ := runs_ren hg hcg h' _ (CRel.refl _ _)
      cases hd'
      rw [← hcfg] at htr'
      refine ⟨_, ?_, fun _ h => h⟩
      rw [← ensuresEvents_procs (ps := Γc.procedures.map (fun p => renameProc (g p) p))]
      exact StepProc.run_done htr'
  refine ⟨fun cfg τ htr => ?_, fun ρ' τ htr => ?_, fun _ ρ' τ htr => ?_, initEnvWF_G hwf⟩
  · obtain ⟨d', htr', -⟩ := hrun htr
    exact ⟨d', τ, htr', rfl⟩
  all_goals
    obtain ⟨d', htr', hd'⟩ := hrun htr
    obtain rfl := hd' ρ' rfl
    exact ⟨ρ', τ, htr', rfl, rfl⟩

end -- public section
/-! ## The entry values of the inputs that are not outputs -/

/-- The renaming of the names of an erasure that `oldInputsRen ins` makes: the `old` name of a
variable of `ins` to the variable, every other name to itself. -/
private def insR (ins : List Core.Expression.Ident) (x : Core.CoreIdent) : Core.CoreIdent :=
  (ins.find? (oldIdent · == x)).getD x

/-- `insR` keeps the heap variable. -/
private theorem insR_heap (ins : List Core.Expression.Ident) : insR ins heapIdent = heapIdent := by
  have hn : ins.find? (oldIdent · == heapIdent) = none := List.find?_eq_none.2 fun z _ => by
    simpa only [beq_iff_eq] using (CopyAssignedInputs.heapIdent_ne_oldIdent z).symm
  simp only [insR, hn, Option.getD_none]

mutual
/-- **The erasure of `e` with the `old` names of `ins` read as the variables is the erasure with
those names renamed (`insR`)**, for an `e` without time binders, in a program without state-reading
functions. -/
private theorem lower_oldInputs (Γ : UnorderedProgram) (hS : Γ.stateFunctions = [])
    (ins : List Core.Expression.Ident) : ∀ (e : LocExpr), e.timePure = true →
    LocExpr.lower Γ (mapExpr (oldInputRead ins) e) =
      LExpr.mapFvarNames (T := Core.CoreLParams) (insR ins) (LocExpr.lower Γ e)
  | .const _ _, _ => by simp only [mapExpr, oldInputRead, LocExpr.lower, LExpr.mapFvarNames_const]
  | .op _ _ _, _ => by
    simp only [mapExpr, oldInputRead, LocExpr.lower, UnorderedProgram.findStateFunc?_eq_none hS,
      LExpr.mapFvarNames_op]
  | .bvar _ _, _ => by simp only [mapExpr, oldInputRead, LocExpr.lower, LExpr.mapFvarNames_bvar]
  | .read m l ty, h => lower_oldInputsRead Γ hS ins m ty l h
  | .abs _ _ _ e, h => by
    simp only [mapExpr, oldInputRead, LocExpr.lower, LExpr.mapFvarNames_abs,
      lower_oldInputs Γ hS ins e h]
  | .quant _ _ _ _ tr e, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at h
    simp [mapExpr, oldInputRead, LocExpr.lower, LExpr.mapFvarNames_quant,
      lower_oldInputs Γ hS ins tr h.1, lower_oldInputs Γ hS ins e h.2, mapFvarNames_guardObj,
      guardRange_mapFix (insR_heap ins), StateLabel.ident, insR_heap]
  | .app _ f e, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at h
    simp only [mapExpr, oldInputRead, LocExpr.lower, LExpr.mapFvarNames_app,
      lower_oldInputs Γ hS ins f h.1, lower_oldInputs Γ hS ins e h.2]
  | .ite _ c t e, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at h
    simp only [mapExpr, oldInputRead, LocExpr.lower, LExpr.mapFvarNames_ite,
      lower_oldInputs Γ hS ins c h.1.1, lower_oldInputs Γ hS ins t h.1.2,
      lower_oldInputs Γ hS ins e h.2]
  | .eq _ a b, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at h
    simp only [mapExpr, oldInputRead, LocExpr.lower, LExpr.mapFvarNames_eq,
      lower_oldInputs Γ hS ins a h.1, lower_oldInputs Γ hS ins b h.2]
/-- `lower_oldInputs` for the read of a location. -/
private theorem lower_oldInputsRead (Γ : UnorderedProgram) (hS : Γ.stateFunctions = [])
    (ins : List Core.Expression.Ident) (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    ∀ (l : Location), l.timePure = true →
    LocExpr.lower Γ (mapExpr (oldInputRead ins) (.read m l ty)) =
      LExpr.mapFvarNames (T := Core.CoreLParams) (insR ins) (LocExpr.lower Γ (.read m l ty))
  | .var n, _ => by
    cases h : ins.find? (oldIdent · == n) with
    | none =>
      simp [mapExpr, oldInputRead, h, mapLocExprsIn, LocExpr.lower, Location.lower, insR,
        StateLabel.ident]
    | some y =>
      simp [mapExpr, oldInputRead, h, LocExpr.lower, Location.lower, insR, StateLabel.ident]
  | .field r f, h => by
    have ih := lower_oldInputs Γ hS ins r h
    have hh := insR_heap ins
    simp only [mapExpr, oldInputRead, mapLocExprsIn, LocExpr.lower, Location.lower]
    split <;> simp [readT, apiCall, fieldConst, unsupportedRead, unsupportedTerm, LExpr.mkApp,
      StateLabel.ident, hh, ih]
  | .elem a i, h => by
    simp only [Location.timePure, Bool.and_eq_true] at h
    have iha := lower_oldInputs Γ hS ins a h.1
    have ihi := lower_oldInputs Γ hS ins i h.2
    have hh := insR_heap ins
    simp only [mapExpr, oldInputRead, mapLocExprsIn, LocExpr.lower, Location.lower]
    split <;> simp [elemAtT, selectT, readT, apiCall, elemsField, unsupportedRead,
      unsupportedTerm, LExpr.mkApp, StateLabel.ident, hh, iha, ihi]
  | .stateAt _ _, h => by simp [Location.timePure] at h
end
/-- An `old` name is an `old` name. -/
private theorem isOldIdent_oldIdent (z : Core.CoreIdent) : (oldIdent z).isOldIdent = true :=
  (Core.isOldIdent_iff_exists_mkOld _).2 ⟨z.name, rfl⟩

/-- `insR` keeps a name that is no `old` name. -/
private theorem insR_notOld (ins : List Core.Expression.Ident) {x : Core.CoreIdent}
    (hx : x.isOldIdent = false) : insR ins x = x := by
  have hn : ins.find? (oldIdent · == x) = none := List.find?_eq_none.2 fun z _ h => by
    rw [beq_iff_eq] at h; rw [← h, isOldIdent_oldIdent] at hx; cases hx
  simp only [insR, hn, Option.getD_none]

/-- The stamps read a name that is no `old` name in the store. -/
private theorem bind_notOld (T : Stamps) (σ : Store) {x : Core.CoreIdent}
    (hx : x.isOldIdent = false) : T.bind σ x = σ x := by
  have hold : ∀ z, x ≠ oldIdent z := fun z h => by rw [h, isOldIdent_oldIdent] at hx; cases hx
  unfold Stamps.bind
  cases hl : labelOf? x with
  | some p => exact absurd (labelOf?_sound (x := p.2) (l := p.1) hl) (hold _)
  | none =>
    cases ho : oldOf? x with
    | some z => exact absurd (oldOf?_sound ho) (hold z)
    | none => rfl

/-- Two stores that agree on the names that are neither `$heap` nor `old` names evaluate alike an
expression that reads neither. -/
private theorem eval_noOld {f : Fac} {σ σ' : Store} {e : Core.Expression.Expr}
    (h : (HasFvars.getFvars (P := Core.Expression) e).any
      (fun x => x.name == readHeapVar || x.isOldIdent) = false)
    (hσ : ∀ x : Core.CoreIdent, x.name ≠ readHeapVar → x.isOldIdent = false → σ' x = σ x) :
    Core.Expression.eval f σ' e = Core.Expression.eval f σ e :=
  Core.Expression.eval_congr e fun y hy => by
    have hy' := List.any_eq_false.1 h y hy
    simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at hy'
    exact hσ y hy'.1 hy'.2

/-- The store of a check reads a name that is neither `$heap` nor an `old` name as the store of
the state. -/
private theorem checkStore_notOld (s : CState) {x : Core.CoreIdent} (hn : x.name ≠ readHeapVar)
    (hx : x.isOldIdent = false) :
    s.checkStore (heapStore s.env.store s.heap) x = s.env.store x := by
  simp only [CState.checkStore, bind_notOld _ _ hx, heapStore, hn, ite_false, Option.or_none]

/-- A store that reads the `old` name of each variable of `ins` as the variable reads the erasure
of `oldInputsRen ins e`, in a program with other procedures and without state-reading functions,
as the erasure of `e`. -/
private theorem eval_oldInputsRen {Γ : UnorderedProgram} (hS : Γ.stateFunctions = [])
    (ps : List Procedure) {ins : List Core.Expression.Ident} {σ : Store}
    (h : ∀ y ∈ ins, σ (oldIdent y) = σ y) (f : Fac) (e : Expr) :
    Core.Expression.eval f σ (eraseExpr { Γ with procedures := ps } (oldInputsRen ins e)) =
      Core.Expression.eval f σ (eraseExpr Γ e) := by
  have hc : σ ∘ insR ins = σ := funext fun x => by
    simp only [Function.comp_apply, insR]
    cases hx : ins.find? (oldIdent · == x) with
    | none => rfl
    | some y =>
      have hy := List.find?_some hx
      rw [beq_iff_eq] at hy
      rw [Option.getD_some, ← hy]
      exact h y (List.mem_of_find?_eq_some hx) |>.symm
  rw [eraseExpr_procs]
  unfold oldInputsRen
  split
  · next he =>
    rw [show eraseExpr Γ (mapExpr (oldInputRead ins) e) =
      LocExpr.lower Γ (mapExpr (oldInputRead ins) e) from rfl, lower_oldInputs Γ hS ins e he,
      ceval_rename, hc]
    rfl
  · rfl
/-- The free variables of a renamed Core expression are the renamed free variables. -/
private theorem fvars_mapFvarNames (g : Core.CoreIdent → Core.CoreIdent)
    (e : Core.Expression.Expr) :
    HasFvars.getFvars (P := Core.Expression) (LExpr.mapFvarNames (T := Core.CoreLParams) g e) =
      (HasFvars.getFvars (P := Core.Expression) e).map g := by
  simp only [HasFvars.getFvars]
  rw [Lambda.getVars_eq_freeVars_idents, Lambda.getVars_eq_freeVars_idents,
    LExpr.freeVars_mapFvarNames (T := Core.CoreLParams), List.map_map, List.map_map]
  rfl

/-- The `$heap` variable or an `old` name. -/
private abbrev heapOrOld (x : Core.CoreIdent) : Bool := x.name == readHeapVar || x.isOldIdent

/-- The erasure of `oldInputsRen ins e` reads `$heap` or an `old` name only if the erasure of `e`
does. -/
private theorem heapOrOld_oldInputsRen {Γ : UnorderedProgram} (hS : Γ.stateFunctions = [])
    (ps : List Procedure) (ins : List Core.Expression.Ident) (e : Expr)
    (h : (HasFvars.getFvars (P := Core.Expression) (eraseExpr Γ e)).any heapOrOld = false) :
    (HasFvars.getFvars (P := Core.Expression)
      (eraseExpr { Γ with procedures := ps } (oldInputsRen ins e))).any heapOrOld = false := by
  rw [eraseExpr_procs]
  unfold oldInputsRen
  split
  · next he =>
    rw [show eraseExpr Γ (mapExpr (oldInputRead ins) e) =
      LocExpr.lower Γ (mapExpr (oldInputRead ins) e) from rfl, lower_oldInputs Γ hS ins e he,
      fvars_mapFvarNames, List.any_map]
    refine List.any_eq_false.2 fun x hx => ?_
    have hx' := List.any_eq_false.1 h x hx
    simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at hx'
    simp only [Function.comp_apply, insR_notOld ins hx'.2]
    exact List.any_eq_false.1 h x hx
  · exact h

/-- The variables `ins` have no `old` name, and their `old` names are no snapshot names. -/
private def InsOK (ins : List Core.Expression.Ident) : Prop :=
  ∀ y ∈ ins, y.isOldIdent = false ∧ labelOf? (oldIdent y) = none

/-- The state `s` holds each variable of `ins` at its value in `σ₀`, which binds it, in its store
and in its entry store. -/
private def InsInv (ins : List Core.Expression.Ident) (σ₀ : Store) (s : CState) : Prop :=
  ∀ y ∈ ins, s.env.store y = σ₀ y ∧ s.times.entry.store y = σ₀ y ∧ (σ₀ y).isSome

/-- The store of a check reads the `old` name of each variable of `ins` as the variable. -/
private theorem checkStore_old {ins : List Core.Expression.Ident} (hok : InsOK ins)
    {σ₀ : Store} {s : CState} (hinv : InsInv ins σ₀ s) :
    ∀ y ∈ ins, s.checkStore (heapStore s.env.store s.heap) (oldIdent y) =
      s.checkStore (heapStore s.env.store s.heap) y := fun y hy => by
  obtain ⟨ho, hl⟩ := hok y hy
  obtain ⟨hs, he, hb⟩ := hinv y hy
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hb
  simp only [CState.checkStore, bind_notOld _ _ ho]
  unfold Stamps.bind
  simp only [hl, oldOf?_oldIdent, EntryVals.read, heapStore, he, hs, hv]
  split <;> rfl

/-- A check evaluated in `σ` emits the event of its condition in `σ`; with a condition of the same
value in `σ'`, the check runs in `σ'` too, and emits the same event up to its condition. -/
private theorem event_rel {Γ Γ' : UnorderedProgram} {k : EventKind} {l : String} {e e' : Expr}
    {md : MD} {f : Fac} {σ σ' σ₁ : Store} {evs : Trace Core.Expression}
    (h : EvalCmdE Core.Expression f σ (eraseCmd Γ (.event k l e md)) σ₁ evs)
    (he : Core.Expression.eval f σ' (eraseExpr Γ' e') = Core.Expression.eval f σ (eraseExpr Γ e)) :
    σ₁ = σ ∧ ∃ evs', EvalCmdE Core.Expression f σ' (eraseCmd Γ' (.event k l e' md)) σ' evs' ∧
      EvRel evs evs' := by
  cases k
  · obtain ⟨rfl, rfl⟩ := EvalCmdE.assert_inv h
    exact ⟨rfl, _, .eval_assert, .cons ⟨rfl, rfl, rfl, he⟩ (.cons ⟨rfl, rfl, rfl, he⟩ .nil)⟩
  · obtain ⟨rfl, rfl⟩ := EvalCmdE.check_inv h
    exact ⟨rfl, _, .eval_check, .cons ⟨rfl, rfl, rfl, he⟩ .nil⟩
  · obtain ⟨rfl, rfl⟩ := EvalCmdE.assume_inv h
    exact ⟨rfl, _, .eval_assume, .cons ⟨rfl, rfl, rfl, he⟩ .nil⟩
  · obtain ⟨rfl, rfl⟩ := EvalCmdE.cover_inv h
    exact ⟨rfl, _, .eval_cover, .cons ⟨rfl, rfl, rfl, he⟩ .nil⟩

/-- **A check runs as the check with the `old` names of `ins` read as the variables**, with an
event of a condition of the same value, from a state that holds each variable of `ins` at its
entry value (`InsInv`), in a program with other procedures and without state-reading
functions. -/
private theorem check_ins {Γ : UnorderedProgram} (hS : Γ.stateFunctions = [])
    (ps : List Procedure) {ins : List Core.Expression.Ident} (hok : InsOK ins) {σ₀ : Store}
    {s s' : CState} (hinv : InsInv ins σ₀ s) {k : EventKind} {l : String} {e : Expr} {md : MD}
    {evs : Trace Core.Expression} (h : EvalIRCmd Γ s (.cmd (.event k l e md)) s' evs) :
    ∃ evs', EvalIRCmd { Γ with procedures := ps } s (.cmd (.event k l (oldInputsRen ins e) md)) s'
      evs' ∧ EvRel evs evs' := by
  have hrd : ∀ (Γ₀ : UnorderedProgram) e, (eraseCmd Γ₀ (.event k l e md)).readsHeap =
      (HasFvars.getFvars (P := Core.Expression) (eraseExpr Γ₀ e)).any heapOrOld := by
    intro Γ₀ e; cases k <;> rfl
  have hc := eval_oldInputsRen hS ps (checkStore_old hok hinv) s.env.factory e
  have hσ : ∀ x : Core.CoreIdent, x.name ≠ readHeapVar → x.isOldIdent = false →
      s.checkStore (heapStore s.env.store s.heap) x = s.env.store x :=
    fun x hn hx => checkStore_notOld s hn hx
  cases h1 : (eraseCmd { Γ with procedures := ps } (.event k l (oldInputsRen ins e) md)).readsHeap
  · have hck : Core.Expression.eval s.env.factory s.env.store
        (eraseExpr { Γ with procedures := ps } (oldInputsRen ins e)) =
        Core.Expression.eval s.env.factory (s.checkStore (heapStore s.env.store s.heap))
          (eraseExpr Γ e) := by
      rw [← eval_noOld (hrd _ _ ▸ h1) hσ, hc]
    cases h with
    | baseState hev₀ hw hrh _ _ =>
      obtain ⟨σ₁, hev₁, rfl⟩ := evalCState_iff.1 hev₀
      obtain ⟨rfl, evs', hev', hr⟩ := event_rel hev₁ (hck.trans (eval_noOld (hrd _ _ ▸ hrh) hσ))
      exact ⟨evs', .baseState (evalCState_iff.2 ⟨_, hev', rfl⟩) (fun _ _ h h' => absurd h h')
        h1 (fun _ _ _ h => nomatch h) (.inl (event_hasRead h1)), hr⟩
    | check hrh hev₀ =>
      obtain ⟨rfl, evs', hev', hr⟩ := event_rel hev₀ hck
      exact ⟨evs', .baseState (evalCState_iff.2 ⟨_, hev', rfl⟩) (fun _ _ h h' => absurd h h')
        h1 (fun _ _ _ h => nomatch h) (.inl (event_hasRead h1)), hr⟩
    | baseHeap hr _ _ _ _ hrh => exact absurd hr (by rw [event_hasRead hrh]; nofun)
  · cases h with
    | baseState _ _ hrh _ _ =>
      rw [hrd, heapOrOld_oldInputsRen hS ps ins e (hrd _ _ ▸ hrh)] at h1
      cases h1
    | check hrh hev₀ =>
      obtain ⟨rfl, evs', hev', hr⟩ := event_rel hev₀ hc
      exact ⟨evs', .check h1 hev', hr⟩
    | baseHeap hr _ _ _ _ hrh => exact absurd hr (by rw [event_hasRead hrh]; nofun)
/-! ## The variables a run does not assign -/

/-- An update of the variables `xs` keeps every other variable. -/
private theorem updateStates_frame {σ σ' : Store} {xs : List Core.Expression.Ident}
    {vs : List SemValue} (h : UpdateStates σ xs vs σ') {y : Core.Expression.Ident} (hy : y ∉ xs) :
    σ' y = σ y := by
  induction h with
  | update_none => rfl
  | update_some hup _ ih =>
    obtain ⟨_, _, hfr⟩ := hup
    simp only [List.mem_cons, not_or] at hy
    rw [ih hy.2, hfr _ (Ne.symm hy.1)]

/-- A name that is not one of `[x.name]` is not `x`. -/
private theorem ne_of_not_mem_name {x y : Core.Expression.Ident} (h : y.name ∉ [x.name]) : x ≠ y :=
  fun he => h (he ▸ List.mem_singleton_self _)

/-- The erasure of a base command keeps the value of a variable the command does not assign. -/
private theorem baseCmd_frame {Γ : UnorderedProgram} {f : Fac} {σ σ' : Store}
    {evs : Trace Core.Expression} {c : Cmd CortexExpression}
    (h : EvalCmdE Core.Expression f σ (eraseCmd Γ c) σ' evs) {y : Core.Expression.Ident}
    (hy : y.name ∉ assignedNames (.cmd c)) : σ' y = σ y := by
  cases c with
  | init x ty e md =>
    cases e with
    | det e => exact (EvalCmdE.init_det_inv h).choose_spec.2.2.2.1 y (ne_of_not_mem_name hy)
    | nondet => exact (EvalCmdE.init_nondet_inv h).choose_spec.2.2.2.1 y (ne_of_not_mem_name hy)
  | set loc e md =>
    cases loc with
    | var x =>
      exact EvalCmdE.set_frame (x := x) h y (ne_of_not_mem_name (by
        simpa only [assignedNames, Location.assigned, List.map_cons, List.map_nil] using hy))
    | _ => exact congrFun (EvalCmdE.assume_inv h).1 y
  | assert => exact congrFun (EvalCmdE.assert_inv h).1 y
  | check => exact congrFun (EvalCmdE.check_inv h).1 y
  | assume => exact congrFun (EvalCmdE.assume_inv h).1 y
  | cover => exact congrFun (EvalCmdE.cover_inv h).1 y

/-- The globals a call passes are globals. -/
private theorem mem_callGlobals {Γ : UnorderedProgram} {p : Procedure} {y : Core.Expression.Ident}
    (h : y ∈ callGlobals Γ p) : y ∈ Γ.globals.map Prod.fst := by
  unfold callGlobals at h
  split at h
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
    exact List.mem_map_of_mem (List.mem_filter.1 hg).1
  · exact h

/-- A call keeps the entry state and the value of a variable that is neither a target nor a
global. -/
private theorem keep_call {Γ : UnorderedProgram} {s s' : CState} {lhs : List Core.Expression.Ident}
    {n : ProcName} {args : List Expr} {md : MD} {evs : Trace Core.Expression}
    (h : CallProc Γ s lhs n args md s' evs) :
    s'.times.entry = s.times.entry ∧ ∀ y, y ∉ lhs → y ∉ Γ.globals.map Prod.fst →
      s'.env.store y = s.env.store y := by
  cases h with
  | normal _ _ _ _ _ _ _ _ hgb _ hup =>
    obtain ⟨_, -, hgb⟩ := hgb
    exact ⟨rfl, fun y hl hg => (updateStates_frame hup hl).trans
      (updateStates_frame hgb fun h => hg (mem_callGlobals h))⟩
  | raised _ _ _ _ _ _ _ hgb =>
    obtain ⟨_, -, hgb⟩ := hgb
    exact ⟨rfl, fun y _ hg => updateStates_frame hgb fun h => hg (mem_callGlobals h)⟩
  | abstract _ _ _ _ _ _ _ _ _ _ hgb _ hup =>
    obtain ⟨_, -, hgb⟩ := hgb
    exact ⟨rfl, fun y hl hg => (updateStates_frame hup hl).trans
      (updateStates_frame hgb fun h => hg (mem_callGlobals h))⟩

/-- **A command keeps the entry state and the value of each variable of `ins` it does not
assign**, when no variable of `ins` is a global. -/
private theorem keep_cmd {Γ : UnorderedProgram} {ins : List Core.Expression.Ident}
    (hgl : ∀ y ∈ ins, y ∉ Γ.globals.map Prod.fst) {s s' : CState} {c : IRCmd}
    {evs : Trace Core.Expression} (h : EvalIRCmd Γ s c s' evs)
    (hc : ∀ y ∈ ins, y.name ∉ assignedNames c) :
    s'.times.entry = s.times.entry ∧ ∀ y ∈ ins, s'.env.store y = s.env.store y := by
  have hl : ∀ {lhs : List Core.Expression.Ident}, (∀ y ∈ ins, y.name ∉ lhs.map (·.name)) →
      ∀ y ∈ ins, y ∉ lhs := fun h y hy hm => h y hy (List.mem_map_of_mem hm)
  have hup : ∀ {x v σ'}, (∀ y ∈ ins, y.name ∉ [x.name]) →
      UpdateState Core.Expression s.env.store x v σ' →
      ∀ y ∈ ins, σ' y = s.env.store y := fun hx hu y hy => by
    obtain ⟨_, _, hfr⟩ := hu; exact hfr y (ne_of_not_mem_name (hx y hy))
  cases h with
  | baseState hev =>
    obtain ⟨σ₁, hev₁, rfl⟩ := evalCState_iff.1 hev
    exact ⟨rfl, fun y hy => baseCmd_frame hev₁ (hc y hy)⟩
  | check => exact ⟨rfl, fun _ _ => rfl⟩
  | baseHeap _ hn hev =>
    refine ⟨rfl, fun y hy => ?_⟩
    simp only [CState.unview]
    split
    · rfl
    · next hne => rw [baseCmd_frame hev (hc y hy)]; simp only [CState.view, hne, ite_false]
  | setLoc _ hl =>
    rcases EvalCLoc.state_eq hl with rfl | ⟨_, rfl⟩ <;> exact ⟨rfl, fun _ _ => rfl⟩
  | new _ _ _ _ hu => exact ⟨rfl, hup hc hu⟩
  | instanceOf _ _ _ _ hu => exact ⟨rfl, hup hc hu⟩
  | newArray _ _ _ _ _ _ _ hu => exact ⟨rfl, hup hc hu⟩
  | readElem _ _ _ _ _ _ _ _ hu => exact ⟨rfl, hup hc hu⟩
  | writeElem => exact ⟨rfl, fun _ _ => rfl⟩
  | arrayLength _ _ _ _ hu => exact ⟨rfl, hup hc hu⟩
  | instanceOfComponent _ _ _ _ hu => exact ⟨rfl, hup hc hu⟩
  | throw => exact ⟨rfl, fun _ _ => rfl⟩
  | snapshot => exact ⟨rfl, fun _ _ => rfl⟩
  | call hcp =>
    obtain ⟨he, hs⟩ := keep_call hcp
    exact ⟨he, fun y hy => hs y (hl hc y hy) (hgl y hy)⟩
  | virtualCall _ _ hcp =>
    obtain ⟨he, hs⟩ := keep_call hcp
    exact ⟨he, fun y hy => hs y (hl hc y hy) (hgl y hy)⟩
/-- A constraint check assigns no variable. -/
private theorem checkOf_assigned {Γ : UnorderedProgram} {a : Bool} {t : String} {e : Expr}
    {md : MD} {c : Cmd CortexExpression} (h : c ∈ checkOf Γ a t e md) :
    assignedNames (.cmd c) = [] := by
  unfold checkOf at h
  split at h
  · cases h
  · split at h <;> simp only [List.mem_singleton] at h <;> subst h <;> rfl

/-- The assumption at a read assigns no variable. -/
private theorem readCheckOf_assigned {Γ : UnorderedProgram} {t : String} {e : Expr}
    {md : MD} {c : Cmd CortexExpression} (h : c ∈ readCheckOf Γ t e md) :
    assignedNames (.cmd c) = [] := by
  obtain ⟨u, -, h⟩ := mem_readCheckOf h
  exact checkOf_assigned h

/-- The check of a cast assigns no variable. -/
private theorem castCheckOf_assigned {Γ : UnorderedProgram} {m : CastMode} {t : String}
    {e : Expr} {md : MD} {c : Cmd CortexExpression} (h : c ∈ castCheckOf Γ m t e md) :
    assignedNames (.cmd c) = [] := by
  cases m
  · exact checkOf_assigned h
  · exact readCheckOf_assigned h

/-- The check of a variable's constraint assigns no variable. -/
private theorem checkVar_assigned {Γ : UnorderedProgram} {vars : List (String × String)}
    {a : Bool} {x : Core.Expression.Ident} {md : MD} {c : Cmd CortexExpression}
    (h : c ∈ checkVar Γ vars a x md) : assignedNames (.cmd c) = [] := by
  unfold checkVar at h
  split at h
  · exact checkOf_assigned h
  · cases h

/-- The assumption after a nondeterministic write assigns no variable. -/
private theorem havocCheck_assigned {Γ : UnorderedProgram} {vars : List (String × String)}
    {x : Core.Expression.Ident} {md : MD} {c : Cmd CortexExpression}
    (h : c ∈ havocCheck Γ vars x md) : assignedNames (.cmd c) = [] := by
  obtain ⟨_, u, -, -, h⟩ := mem_havocCheck h
  exact checkOf_assigned h

/-- A guarded check assigns what the check does. -/
private theorem guardCheck_assigned (v : String) (c : Cmd CortexExpression) :
    assignedNames (.cmd (guardCheck v c)) = assignedNames (.cmd c) := by
  cases c <;> rfl

/-- The checks of the arguments of a call assign no variable. -/
private theorem callPreChecks_assigned {Γ : UnorderedProgram} {q : ProcName} {args : List Expr}
    {md : MD} {c : Cmd CortexExpression} (h : c ∈ callPreChecks Γ q args md) :
    assignedNames (.cmd c) = [] := by
  obtain ⟨⟨t?, a⟩, -, h⟩ := List.mem_flatMap.1 h
  repeat' split at h
  all_goals first | exact checkOf_assigned h | cases h

/-- The checks of the results of a call assign no variable. -/
private theorem callPostChecks_assigned {Γ : UnorderedProgram} {vars : List (String × String)}
    {lhs : List Core.Expression.Ident} {q : ProcName} {md : MD} {c : Cmd CortexExpression}
    (h : c ∈ callPostChecks Γ vars lhs q md) : assignedNames (.cmd c) = [] := by
  have hp : ∀ c ∈ ((procConstrained Γ q).2.zip lhs).flatMap (fun (t?, x) =>
      (match t? with
        | some t => checkOf Γ false t (mkFvar x.name) md
        | none => []) ++
      (if vars.lookup x.name == t? then [] else checkVar Γ vars true x md)),
      assignedNames (.cmd c) = [] := fun c h => by
    obtain ⟨⟨t?, x⟩, -, h⟩ := List.mem_flatMap.1 h
    rcases List.mem_append.1 h with h | h
    · split at h
      · exact checkOf_assigned h
      · cases h
    · split at h
      · cases h
      · exact checkVar_assigned h
  unfold callPostChecks at h
  split at h
  · obtain ⟨c₀, h₀, rfl⟩ := List.mem_map.1 h
    rw [guardCheck_assigned]; exact hp c₀ h₀
  · exact hp c h

/-- The checks of the initializers of an allocation assign no variable. -/
private theorem newChecks_assigned {Γ : UnorderedProgram} {ty : TypeName}
    {inits : List (FieldRef × Expr)} {md : MD} {c : Cmd CortexExpression}
    (h : c ∈ newChecks Γ ty inits md) : assignedNames (.cmd c) = [] := by
  obtain ⟨⟨r, d⟩, -, h⟩ := List.mem_flatMap.1 h
  repeat' split at h
  all_goals first | exact checkOf_assigned h | cases h

/-- The commands of the checks around a base command assign only what the command does. -/
private theorem checkedBaseCmd_assigned {Γ : UnorderedProgram} {vars : List (String × String)}
    {c c₀ : Cmd CortexExpression} (h : c ∈ checkedBaseCmd Γ vars c₀) :
    assignedNames (.cmd c) ⊆ assignedNames (.cmd c₀) := by
  unfold checkedBaseCmd at h
  split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
    rcases h with rfl | h
  all_goals first
    | exact List.Subset.refl _
    | (rw [checkVar_assigned h]; exact List.nil_subset _)
    | (rw [havocCheck_assigned h]; exact List.nil_subset _)

/-- The checks around a command assign only what the command does. -/
private theorem checkedCmd_assigned {Γ : UnorderedProgram} {vars : List (String × String)}
    {c c' : IRCmd} (h : c' ∈ checkedCmd Γ vars c) : assignedNames c' ⊆ assignedNames c := by
  have hm : ∀ {l : List (Cmd CortexExpression)} {A : List String},
      (∀ c ∈ l, assignedNames (.cmd c) ⊆ A) → c' ∈ l.map .cmd → assignedNames c' ⊆ A :=
    fun hl hm => by
      obtain ⟨c₀, h₀, rfl⟩ := List.mem_map.1 hm
      exact hl c₀ h₀
  have hap : ∀ {l l' : List (Cmd CortexExpression)} {A : List String},
      (∀ c ∈ l, assignedNames (.cmd c) ⊆ A) → (∀ c ∈ l', assignedNames (.cmd c) ⊆ A) →
      ∀ c ∈ l ++ l', assignedNames (.cmd c) ⊆ A :=
    fun h₁ h₂ c h => (List.mem_append.1 h).elim (h₁ c) (h₂ c)
  have hz : ∀ {l : List (Cmd CortexExpression)} {A : List String},
      (∀ c ∈ l, assignedNames (.cmd c) = []) → ∀ c ∈ l, assignedNames (.cmd c) ⊆ A :=
    fun hl c h => hl c h ▸ List.nil_subset _
  have hv : ∀ {x md} {c₀ : Cmd CortexExpression} {b : Bool},
      c₀ ∈ (if b then [] else checkVar Γ vars true x md) → assignedNames (.cmd c₀) = [] :=
    fun {x md c₀ b} h => by
      split at h
      · cases h
      · exact checkVar_assigned h
  unfold checkedCmd at h
  split at h
  all_goals (try split at h)
  all_goals revert h
  all_goals try simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
    or_imp]
  all_goals repeat' apply And.intro
  all_goals intro h
  all_goals first
    | (subst h; exact List.Subset.refl _)
    | (refine hm ?_ h
       repeat' first
         | apply hap
         | (intro _ h₀; exact absurd h₀ List.not_mem_nil)
         | (apply hz; intro c₀ h₀
            first
              | exact checkOf_assigned h₀ | exact readCheckOf_assigned h₀
              | exact castCheckOf_assigned h₀ | exact checkVar_assigned h₀ | exact hv h₀
              | exact newChecks_assigned h₀ | exact callPreChecks_assigned h₀
              | exact callPostChecks_assigned h₀)
         | exact fun c₀ h₀ => checkedBaseCmd_assigned h₀)


/-! ## Runs with the entry values of the inputs read as the inputs -/

/-- The renaming of `lowerOldInputs`: each `old` name of an input of `p` that is not an output read
as the input. -/
private abbrev gIns (p : Procedure) : Expr → Expr := oldInputsRen (soleInputs p)

/-- The relation of a condition `e` to its renaming for the variables `ins`. -/
private abbrev QI (ins : List Core.Expression.Ident) (e e' : Expr) : Prop := e' = oldInputsRen ins e

/-- The facts that `inputsPass` checks of a program `Γ`: no state-reading function, and for each
procedure, no parameter with an `old` name; for each input that is not an output, no `old` name
that names a snapshot, no global of its name, no precondition that reads its `old` name, and a
body that neither assigns it nor binds it in a handler; and a lowering that keeps the globals the
contract reads. -/
private structure InsHyps (Γ : UnorderedProgram) : Prop where
  noState : Γ.stateFunctions = []
  ok : ∀ p ∈ Γ.procedures, InsOK (soleInputs p)
  params : ∀ p ∈ Γ.procedures, ∀ x ∈ p.inputs ++ p.outputs, x.1.isOldIdent = false
  globals : ∀ p ∈ Γ.procedures, ∀ y ∈ soleInputs p, y.name ∉ Γ.globals.map (·.1.name)
  requires : ∀ p ∈ Γ.procedures, ∀ pre ∈ p.requires,
    oldInputsRen (soleInputs p) pre.cond = pre.cond
  reads : ∀ p ∈ Γ.procedures, (lowerOldInputs p).contractReads (Γ.globals.map (·.1.name)) =
    p.contractReads (Γ.globals.map (·.1.name))
  body : ∀ p ∈ Γ.procedures, ∀ b, p.body = some b → ∀ y ∈ soleInputs p,
    y.name ∉ b.assignedNames ∧ ∀ h ∈ b.handlers, h.binder ≠ y

/-- The store a postcondition of `p` reads, at stamps `T` that hold the entry value of each input
that is not an output, binds the `old` name of each such input as the input. -/
private theorem postStore_old {Γ : UnorderedProgram} {p : Procedure}
    (hpar : ∀ x ∈ p.inputs ++ p.outputs, x.1.isOldIdent = false)
    (hgl : ∀ y ∈ soleInputs p, y.name ∉ Γ.globals.map (·.1.name)) (hok : InsOK (soleInputs p))
    {σ₀ : Store} {T : Stamps} (σ : Store)
    (hT : ∀ y ∈ soleInputs p, T.entry.store y = σ₀ y ∧ (σ₀ y).isSome) : ∀ y ∈ soleInputs p,
      postStore (entryOld Γ (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀) (T.bind σ)
        (oldIdent y) =
      postStore (entryOld Γ (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀) (T.bind σ) y := by
  intro y hy
  obtain ⟨hin, hout⟩ : y ∈ p.inputs.map Prod.fst ∧ y ∉ p.outputs.map Prod.fst := by
    simpa only [soleInputs, List.mem_filter, decide_eq_true_eq] using hy
  obtain ⟨ho, hl⟩ := hok y hy
  obtain ⟨he, hb⟩ := hT y hy
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hb
  have h1 : (Γ.globals.map Prod.fst ++
      (p.inputs.map Prod.fst).filter (· ∈ p.outputs.map Prod.fst)).find?
      (Core.CoreIdent.mkOld ·.name == y) = none := List.find?_eq_none.2 fun z _ h => by
    rw [beq_iff_eq] at h
    rw [← h, (Core.isOldIdent_iff_exists_mkOld _).2 ⟨z.name, rfl⟩] at ho
    cases ho
  have h2 : (Γ.globals.map Prod.fst ++
      (p.inputs.map Prod.fst).filter (· ∈ p.outputs.map Prod.fst)).find?
      (Core.CoreIdent.mkOld ·.name == oldIdent y) = none := List.find?_eq_none.2 fun z hz h => by
    rw [beq_iff_eq] at h
    obtain rfl := Core.CoreIdent.eq_of_mkOld_eq h
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨⟨g, t⟩, hg, rfl⟩ := List.mem_map.1 hz
      exact hgl _ hy (List.mem_map.2 ⟨(g, t), hg, rfl⟩)
    · exact hout (of_decide_eq_true (List.mem_filter.1 hz).2)
  have h3 : oldIdent y ∉ p.inputs.map Prod.fst := fun h => by
    obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h
    have hx' := hpar x (List.mem_append_left _ hx)
    rw [hxe, isOldIdent_oldIdent] at hx'
    cases hx'
  unfold postStore entryOld
  rw [h1, h2]
  simp only [h3, false_and, ite_false, hin, hout, not_false_eq_true, and_self, ite_true, hv,
    Option.none_or, Option.some_or]
  unfold Stamps.bind
  simp only [hl, oldOf?_oldIdent, EntryVals.read, he, hv]
  split <;> rfl

/-- The events `mk` of the postconditions `L` are those of `L` with the `old` names of `ins` read
as the variables, up to the values of the conditions (`EvRel`), in a store that reads each such
`old` name as the variable, in a program with other procedures and without state-reading
functions. -/
private theorem postEventsAt_rel {Γ : UnorderedProgram} (hS : Γ.stateFunctions = [])
    (ps : List Procedure) {ins : List Core.Expression.Ident}
    {mk : EventArg Core.Expression → Event Core.Expression}
    (hmk : ∀ a b : EventArg Core.Expression, b.label = a.label → b.metadata = a.metadata →
      b.factory = a.factory → Core.Expression.eval b.factory b.store b.expr =
        Core.Expression.eval a.factory a.store a.expr → SameCond (mk a) (mk b))
    {f : Fac} {σ : Store} (h : ∀ y ∈ ins, σ (oldIdent y) = σ y) (L : List Postcondition) :
    EvRel (postEventsAt mk Γ f σ L) (postEventsAt mk { Γ with procedures := ps } f σ
      (L.map fun post => { post with cond := oldInputsRen ins post.cond })) := by
  induction L with
  | nil => exact List.Rel₂.nil
  | cons post L ih => exact .cons (hmk _ _ rfl rfl rfl (eval_oldInputsRen hS ps h f post.cond)) ih

/-- The postcondition events of a normal return of the lowered `p` are those of `p` up to the
values of the conditions (`EvRel`), at a state that holds the entry value of each input of `p`
that is not an output (`InsInv`). -/
private theorem ensuresEvents_ins {Γ : UnorderedProgram} (hH : InsHyps Γ) {p : Procedure}
    (hp : p ∈ Γ.procedures) (ps : List Procedure) {σ₀ : Store} {s : CState}
    (hinv : InsInv (soleInputs p) σ₀ s) :
    EvRel (ensuresEvents Γ p.ensures (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀ s)
      (ensuresEvents { Γ with procedures := ps } (lowerOldInputs p).ensures
        (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀ s) := by
  unfold ensuresEvents
  rw [show (lowerOldInputs p).ensures.filter (!·.free) = (p.ensures.filter (!·.free)).map
      fun post => { post with cond := oldInputsRen (soleInputs p) post.cond } by
    simp only [lowerOldInputs, renameProc, List.filter_map]; rfl]
  exact postEventsAt_rel (mk := Event.check) hH.noState ps
    (fun _ _ h₁ h₂ h₃ h₄ => ⟨h₁, h₂, h₃, h₄⟩)
    (postStore_old (hH.params p hp) (hH.globals p hp) (hH.ok p hp) _
      fun y hy => ⟨(hinv y hy).2.1, (hinv y hy).2.2⟩) _

/-- The assumed postconditions of a call of the lowered abstract `p` are those of `p` up to the
values of the conditions (`EvRel`), from an entry store that binds the inputs. -/
private theorem assumeEnsuresEvents_ins {Γ : UnorderedProgram} (hH : InsHyps Γ) {p : Procedure}
    (hp : p ∈ Γ.procedures) (ps : List Procedure) {f : Fac} {σ₀ : Store} {h₀ : SemValue}
    {σ₁ : Store} (hb : ∀ y ∈ soleInputs p, (σ₀ y).isSome) :
    EvRel (assumeEnsuresEvents Γ p f σ₀ h₀ σ₁)
      (assumeEnsuresEvents { Γ with procedures := ps } (lowerOldInputs p) f σ₀ h₀ σ₁) :=
  postEventsAt_rel (mk := Event.assume) hH.noState ps (fun _ _ h₁ h₂ h₃ h₄ => ⟨h₁, h₂, h₃, h₄⟩)
    (postStore_old (T := Stamps.init σ₀ h₀) (hH.params p hp) (hH.globals p hp) (hH.ok p hp) _
      fun y hy => ⟨rfl, hb y hy⟩) _

/-- The lowering keeps the preconditions of a procedure of `Γ`. -/
private theorem requires_lower {Γ : UnorderedProgram} (hH : InsHyps Γ) {p : Procedure}
    (hp : p ∈ Γ.procedures) : (lowerOldInputs p).requires = p.requires := by
  simp only [lowerOldInputs, renameProc]
  refine (List.map_congr_left fun pre hpre => ?_).trans (List.map_id _)
  rw [hH.requires p hp pre hpre]; rfl

/-- A check of a procedure's exit assigns no variable. -/
private theorem exitChecks_assigned {Γ : UnorderedProgram} {p : Procedure}
    {c : Cmd CortexExpression} (h : c ∈ exitChecks Γ p) : assignedNames (.cmd c) = [] := by
  obtain ⟨⟨x, _⟩, -, h⟩ := List.mem_flatMap.1 h
  obtain ⟨c₀, h₀, rfl⟩ := List.mem_map.1 h
  split
  · rw [guardCheck_assigned]; exact checkVar_assigned h₀
  · exact checkVar_assigned h₀

/-- No command of a block of `g` assigns a variable of `ins`, and no handler of a block binds
one. -/
private def BlocksOK (ins : List Core.Expression.Ident) (g : CFG Label IBlock) : Prop :=
  ∀ t blk, g.blocks.lookup t = some blk →
    (∀ c ∈ blk.cmds, ∀ y ∈ ins, y.name ∉ assignedNames c) ∧ ∀ h ∈ blk.handlers, h.binder ∉ ins

/-- The CFG of a body that neither assigns a variable of `ins` nor binds one in a handler has
the blocks `BlocksOK` asks for. -/
private theorem blocksOK_frame {Γ : UnorderedProgram} {p : Procedure} {b : Body}
    {ins : List Core.Expression.Ident}
    (h : ∀ y ∈ ins, y.name ∉ b.assignedNames ∧ ∀ h ∈ b.handlers, h.binder ≠ y) :
    BlocksOK ins ((procFrame Γ p b).cfg Γ) := by
  intro t blk hl
  obtain ⟨b₀, hb₀, rfl⟩ := lookup_frCfg.1 hl
  refine ⟨fun c hc y hy hm => ?_, fun hd hd' hy => (h _ hy).2 hd (List.mem_filter.1 hd').1 rfl⟩
  simp only [Fr.blockCmds, List.mem_append, List.mem_flatMap] at hc
  rcases hc with ⟨c₀, hc₀, hc⟩ | hc
  · exact (h y hy).1 (List.mem_flatMap.2 ⟨(t, b₀), List.mem_of_lookup_eq_some hb₀,
      List.mem_flatMap.2 ⟨c₀, hc₀, checkedCmd_assigned hc hm⟩⟩)
  · split at hc
    · obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.1 hc
      rw [exitChecks_assigned hc₁] at hm
      exact List.not_mem_nil hm
    · exact List.not_mem_nil hc

/-- A configuration of a run whose blocks neither assign a variable of `ins` nor bind one in a
handler (`BlocksOK`), whose remaining commands assign none, and whose state holds each at its
value in `σ₀` (`InsInv`). -/
private def CfgOK (ins : List Core.Expression.Ident) (σ₀ : Store) : CConfig → Prop
  | .atBlock g _ s => BlocksOK ins g ∧ InsInv ins σ₀ s
  | .inBlock g _ cs _ s =>
    BlocksOK ins g ∧ (∀ c ∈ cs, ∀ y ∈ ins, y.name ∉ assignedNames c) ∧ InsInv ins σ₀ s
  | .returned s => InsInv ins σ₀ s
  | .raised _ _ => True

/-- Every configuration has the property `CfgOK` for no variable. -/
private theorem CfgOK.nil (σ₀ : Store) : ∀ c, CfgOK [] σ₀ c
  | .atBlock .. => ⟨fun _ _ _ => ⟨fun _ _ => nofun, fun _ _ => nofun⟩, nofun⟩
  | .inBlock .. => ⟨fun _ _ _ => ⟨fun _ _ => nofun, fun _ _ => nofun⟩, fun _ _ => nofun, nofun⟩
  | .returned _ => nofun
  | .raised _ _ => trivial

/-- **Runs of the program with each procedure lowered by `lowerOldInputs`**, for a program with
the facts `inputsPass` checks (`InsHyps`). A command runs as each related command does (`CmdRel`)
from a state that holds the variables `ins` at their values in `σ₀` (`InsInv`), a call and a body
as in the lowered program, and a run from a configuration that assigns no variable of `ins`
(`CfgOK`) as from each related one (`CRel`), to a related configuration, with events of
conditions of the same values (`EvRel`). By mutual induction over commands, calls and bodies. -/
private theorem runs_ins {Γ : UnorderedProgram} (hH : InsHyps Γ) {c c' : CConfig}
    {evs : Trace Core.Expression} (h : ReflTransTrace (StepCortex Γ (EvalIRCmd Γ)) c evs c') :
    ∀ ins σ₀ d, InsOK ins → (∀ y ∈ ins, y ∉ Γ.globals.map Prod.fst) → CRel (QI ins) c d →
      CfgOK ins σ₀ c → ∃ d' evs', ReflTransTrace (StepCortex (withG Γ gIns)
        (EvalIRCmd (withG Γ gIns))) d evs' d' ∧ EvRel evs evs' ∧ CRel (QI ins) c' d' ∧
        CfgOK ins σ₀ c' := by
  have hpc := procConstrained_G (Γ := Γ) (g := gIns)
  have harr := arrayTysKept_G (Γ := Γ) (g := gIns)
  have hiso : ∀ n, ((withG Γ gIns).findProcedure? n).isSome = (Γ.findProcedure? n).isSome :=
    fun n => by simp only [findProcedure_G, Option.isSome_map]
  have hfp : ∀ {n p}, Γ.findProcedure? n = some p →
      (withG Γ gIns).findProcedure? n = some (renameProc (gIns p) p) := fun h => by
    simp only [findProcedure_G, h, Option.map_some]
  have hmem : ∀ {n p}, Γ.findProcedure? n = some p → p ∈ Γ.procedures :=
    fun h => List.mem_of_find?_eq_some h
  have hce := checkEvents_procs (Γ := Γ) (ps := Γ.procedures.map (fun p => renameProc (gIns p) p))
  have hent : ∀ p, entryChecks (withG Γ gIns) (renameProc (gIns p) p) = entryChecks Γ p :=
    fun p => by rw [entryChecks_G]; rfl
  have hreq : ∀ {p}, p ∈ Γ.procedures → ∀ md f σ,
      requiresEvents (withG Γ gIns) (renameProc (gIns p) p) md f σ = requiresEvents Γ p md f σ :=
    fun hp md f σ => by
      rw [requiresEvents_procs]
      simp only [requiresEvents,
        show (renameProc (gIns _) _).requires = _ from requires_lower hH hp]
      rfl
  have hnu : ∀ {n : ProcName} {p : Procedure} {f : Fac} {σ : Store}, p ∈ Γ.procedures →
      (n = nullableValueName → ∀ pre ∈ p.requires, pre.free = false →
        Core.Expression.eval f σ (eraseExpr Γ pre.cond) ≠
          some (HasBool.ffVal (P := Core.Expression) f)) →
      (n = nullableValueName → ∀ pre ∈ (renameProc (gIns p) p).requires, pre.free = false →
        Core.Expression.eval f σ (eraseExpr (withG Γ gIns) pre.cond) ≠
          some (HasBool.ffVal (P := Core.Expression) f)) := fun hp hn hn' pre hpre hfr => by
    rw [eraseExpr_procs]
    exact hn hn' pre (requires_lower hH hp ▸ hpre) hfr
  have hcg : ∀ p ∈ Γ.procedures, callGlobals Γ (renameProc (gIns p) p) = callGlobals Γ p :=
    fun p hp => by
      simp only [callGlobals, contractGlobals, renameProc, Option.isNone_map]
      rw [← hH.reads p hp]; rfl
  have hbody : ∀ {p b}, p.body = some b →
      (renameProc (gIns p) p).body = some (renameBody (gIns p) b) :=
    fun {p _} hb => by simp only [renameProc, hb, Option.map_some]
  have hgl : ∀ {p}, p ∈ Γ.procedures → ∀ y ∈ soleInputs p, y ∉ Γ.globals.map Prod.fst :=
    fun hp y hy hm => by
      obtain ⟨⟨z, t⟩, hz, rfl⟩ := List.mem_map.1 hm
      exact hH.globals _ hp _ hy (List.mem_map.2 ⟨(z, t), hz, rfl⟩)
  have hinit : ∀ {f σ p args lhs σ₀ h}, CallFrame Γ f σ p args lhs σ₀ →
      InsInv (soleInputs p) σ₀ (.init ⟨σ₀, f⟩ h) :=
    fun hcf y hy => ⟨rfl, rfl, EntryReads.callFrame_inputs hcf y (List.mem_filter.1 hy).1⟩
  have hhf : ∀ {blk blk' : IBlock} {ty h}, blk'.handlers = blk.handlers →
      blk.handlerFor? Γ ty = h → blk'.handlerFor? (withG Γ gIns) ty = h := fun hh' hhf => by
    rw [handlerFor_procs]; simp only [IBlock.handlerFor?, hh']; exact hhf
  have hkeep : ∀ {ins σ₀ s s' c evs}, (∀ y ∈ ins, y ∉ Γ.globals.map Prod.fst) →
      EvalIRCmd Γ s c s' evs → (∀ y ∈ ins, y.name ∉ assignedNames c) → InsInv ins σ₀ s →
      InsInv ins σ₀ s' := fun hg hev hc hinv y hy => by
    obtain ⟨he, hs⟩ := keep_cmd hg hev hc
    obtain ⟨h₁, h₂, h₃⟩ := hinv y hy
    exact ⟨(hs y hy).trans h₁, he ▸ h₂, h₃⟩
  refine (EvalIRCmd.rec_1
    (motive_1 := fun s c s' evs _ => ∀ ins σ₀ c', CmdRel (QI ins) c c' → InsOK ins →
      InsInv ins σ₀ s → ∃ evs', EvalIRCmd (withG Γ gIns) s c' s' evs' ∧ EvRel evs evs')
    (motive_2 := fun s lhs n args md s' evs _ =>
      ∃ evs', CallProc (withG Γ gIns) s lhs n args md s' evs' ∧ EvRel evs evs')
    (motive_3 := fun p s₀ evs r _ => p ∈ Γ.procedures → InsInv (soleInputs p) s₀.env.store s₀ →
      ∃ evs', RunBody (withG Γ gIns) (renameProc (gIns p) p) s₀ evs' r ∧ EvRel evs evs' ∧
        ∀ sE, r = .returned sE → InsInv (soleInputs p) s₀.env.store sE)
    (motive_4 := fun c evs c' _ => ∀ ins σ₀ d, InsOK ins →
      (∀ y ∈ ins, y ∉ Γ.globals.map Prod.fst) → CRel (QI ins) c d → CfgOK ins σ₀ c →
      ∃ d' evs', ReflTransTrace (StepCortex (withG Γ gIns) (EvalIRCmd (withG Γ gIns))) d evs' d' ∧
        EvRel evs evs' ∧ CRel (QI ins) c' d' ∧ CfgOK ins σ₀ c')
    (motive_5 := fun c evs c' _ => ∀ ins σ₀ d, InsOK ins →
      (∀ y ∈ ins, y ∉ Γ.globals.map Prod.fst) → CRel (QI ins) c d → CfgOK ins σ₀ c →
      ∃ d' evs', StepCortex (withG Γ gIns) (EvalIRCmd (withG Γ gIns)) d evs' d' ∧
        EvRel evs evs' ∧ CRel (QI ins) c' d' ∧ CfgOK ins σ₀ c')
    (motive_6 := fun c evs c' _ => ∀ ins σ₀ d, InsOK ins →
      (∀ y ∈ ins, y ∉ Γ.globals.map Prod.fst) → CRel (QI ins) c d → CfgOK ins σ₀ c →
      ∃ d' evs', StepCortex (withG Γ gIns) (EvalIRCmd (withG Γ gIns)) d evs' d' ∧
        EvRel evs evs' ∧ CRel (QI ins) c' d' ∧ CfgOK ins σ₀ c')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ h)
  · intro s c s' evs hev hw hr hn hh ins σ₀ c' hc hok hinv
    rcases hc with rfl | ⟨k, l, e, e', md, ⟨⟩, rfl, rfl⟩
    · exact ⟨evs, .baseState (by rw [eraseCmd_procs]; exact hev) hw
        (by rw [eraseCmd_procs]; exact hr) hn (by rw [sfReads_procs]; exact hh),
        CopyAssignedInputs.EvRel.refl _⟩
    · exact check_ins hH.noState _ hok hinv (.baseState hev hw hr hn hh)
  · intro s c σ evs hr hev ins σ₀ c' hc hok hinv
    rcases hc with rfl | ⟨k, l, e, e', md, ⟨⟩, rfl, rfl⟩
    · exact ⟨evs, .check (by rw [eraseCmd_procs]; exact hr) (by rw [eraseCmd_procs]; exact hev),
        CopyAssignedInputs.EvRel.refl _⟩
    · exact check_ins hH.noState _ hok hinv (.check hr hev)
  · intro s c σ' evs hc hn hev hw hl hr ins σ₀ c' hc' hok hinv
    rcases hc' with rfl | ⟨k, l, e, e', md, ⟨⟩, rfl, rfl⟩
    · exact ⟨evs, .baseHeap (by rw [sfReads_procs]; exact hc) hn
        (by rw [eraseCmd_procs]; exact hev) hw hl
        (by rw [eraseCmd_procs]; exact hr), CopyAssignedInputs.EvRel.refl _⟩
    · exact check_ins hH.noState _ hok hinv (.baseHeap hc hn hev hw hl hr)
  · rintro s loc rhs md s' hn hl _ _ c' (rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩) - -
    exact ⟨_, .setLoc hn (EvalCLoc.congr ceval_procs.symm rfl fieldMonoTy_procs.symm
      checkedConstraint_procs.symm hn hl), CopyAssignedInputs.EvRel.refl _⟩
  · rintro s x ty inits md cd v h₁ h' σ' hc hn hw hv hu hov _ _ c' (rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩)
      - -
    exact ⟨_, .new hc hn (by rw [newWrites_procs, listedFields_procs]; exact hw) hv hu
      (by rw [objConstrained_procs]; exact hov), CopyAssignedInputs.EvRel.refl _⟩
  · rintro s x obj ty md v mty b σ' hm ho htt hv hu _ _ c' (rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩) - -
    exact ⟨_, .instanceOf hm (by rw [ceval_procs]; exact ho) (by rw [typeTest_procs]; exact htt)
      hv hu, CopyAssignedInputs.EvRel.refl _⟩
  · rintro s x ety len md t n v h' σ' hty hat hinh hl hint hnew hv hu _ _ c'
      (rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩) - -
    refine ⟨_, ?_, CopyAssignedInputs.EvRel.refl _⟩
    rw [← negLenEvents_procs (Γ := Γ) (ps := Γ.procedures.map (fun p => renameProc (gIns p) p))]
    exact .newArray hty ((harr _).2 hat) (by rw [elemInhabited_procs]; exact hinh)
      (by rw [ceval_procs]; exact hl) hint (by rw [newArr_procs harr]; exact hnew) hv hu
  · rintro s x arr idx ety md a i t w σ' ha hal hi hint hty hat hw hv hu _ _ c'
      (rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩) - -
    refine ⟨_, ?_, CopyAssignedInputs.EvRel.refl _⟩
    rw [← boundsEvents_procs (Γ := Γ) (ps := Γ.procedures.map (fun p => renameProc (gIns p) p))]
    exact .readElem (by rw [ceval_procs]; exact ha) hal (by rw [ceval_procs]; exact hi) hint hty
      ((harr _).2 hat) (by rw [eraseMono_procs]; exact hw) hv hu
  · rintro s arr idx rhs ety md a i w t h' ha hal hi hint hw hs hty hat hwt hwr _ _ c'
      (rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩) - -
    refine ⟨_, ?_, CopyAssignedInputs.EvRel.refl _⟩
    rw [← boundsEvents_procs (Γ := Γ) (ps := Γ.procedures.map (fun p => renameProc (gIns p) p)),
      ← hce, ← checkOf_procs (Γ := Γ) (ps := Γ.procedures.map (fun p => renameProc (gIns p) p))]
    exact .writeElem (by rw [ceval_procs]; exact ha) hal (by rw [ceval_procs]; exact hi) hint
      (by rw [ceval_procs]; exact hw) hs hty ((harr _).2 hat) (by rw [eraseMono_procs]; exact hwt)
      (by rw [eraseMono_procs]; exact hwr)
  · rintro s x arr md a n σ' ha hal hn hv hu _ _ c' (rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩) - -
    exact ⟨_, .arrayLength (by rw [ceval_procs]; exact ha) hal hn hv hu,
      CopyAssignedInputs.EvRel.refl _⟩
  · rintro s x obj arr md v a b σ' ho ha hct hv hu _ _ c' (rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩) - -
    exact ⟨_, .instanceOfComponent (by rw [ceval_procs]; exact ho) (by rw [ceval_procs]; exact ha)
      (by rw [componentTest_procs]; exact hct) hv hu, CopyAssignedInputs.EvRel.refl _⟩
  · rintro s e md v ho hs _ _ c' (rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩) - -
    exact ⟨_, .throw (by rw [ceval_procs]; exact ho) hs, CopyAssignedInputs.EvRel.refl _⟩
  · rintro s l md _ _ c' (rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩) - -
    exact ⟨_, .snapshot, CopyAssignedInputs.EvRel.refl _⟩
  · rintro s lhs n args md s' evs _ ⟨evs', h', hr⟩ _ _ c' (rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩) - -
    exact ⟨evs', .call h', hr⟩
  · rintro s lhs owner meth r rs md v t s' evs ho hd _ ⟨evs', h', hr⟩ _ _ c'
      (rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩) - -
    have hpre : callPreChecks (withG Γ gIns) = callPreChecks Γ := by
      funext q args md; simp only [callPreChecks]; rw [hpc]; rfl
    have h'' := EvalIRCmd.virtualCall (Γ := withG Γ gIns) (by rw [ceval_procs]; exact ho) hd
      (by rw [dispatch_procs hiso]; exact h')
    rw [stateCheckEvents_procs, hpre] at h''
    exact ⟨_, h'', (CopyAssignedInputs.EvRel.refl _).append hr⟩
  · intro s lhs n args md p σ₀ evs sE outs σG σ' hfp' habs' hcf hs₀ hnu' hrb hnd hrd hgb hrel hup
      ih
    have hp := hmem hfp'
    have hc := hcg p hp
    obtain ⟨evs', hrb', hr, hinvE⟩ := ih hp (hinit hcf)
    have h' := CallProc.normal (Γ := withG Γ gIns) (md := md) (p := renameProc (gIns p) p)
      (hfp hfp') (by rw [isAbstract_G]; exact habs') (by rw [callFrame_G hc]; exact hcf) hs₀
      (hnu hp hnu') hrb' hnd hrd (by rw [globalsBack_G hc]; exact hgb) hrel hup
    rw [hreq hp, hent, hce] at h'
    exact ⟨_, h', ((CopyAssignedInputs.EvRel.refl _).append hr).append
      (ensuresEvents_ins hH hp _ (hinvE _ rfl))⟩
  · intro s lhs n args md p σ₀ evs sE v σG hfp' habs' hcf hs₀ hnu' _ hnd hgb ih
    have hp := hmem hfp'
    have hc := hcg p hp
    obtain ⟨evs', hrb', hr, -⟩ := ih hp (hinit hcf)
    have h' := CallProc.raised (Γ := withG Γ gIns) (md := md) (p := renameProc (gIns p) p)
      (hfp hfp') (by rw [isAbstract_G]; exact habs') (by rw [callFrame_G hc]; exact hcf) hs₀
      (hnu hp hnu') hrb' hnd (by rw [globalsBack_G hc]; exact hgb)
    rw [hreq hp, hent, hce] at h'
    exact ⟨_, h', (CopyAssignedInputs.EvRel.refl _).append hr⟩
  · intro s lhs n args md p σ₀ σ₁ outs σG σ' h' hfp' habs' hcf hs₀ hhav hh hgr hs₁ hnd hrd hgb hrel
      hup
    have hp := hmem hfp'
    have hc := hcg p hp
    have h'' := CallProc.abstract (Γ := withG Γ gIns) (md := md) (p := renameProc (gIns p) p)
      (hfp hfp') (by rw [isAbstract_G]; exact habs') (by rw [callFrame_G hc]; exact hcf) hs₀ hhav
      hh (by rw [cortexGrows_procs harr]; exact hgr) hs₁ hnd hrd
      (by rw [globalsBack_G hc]; exact hgb) hrel hup
    rw [hreq hp, hent, hce] at h''
    exact ⟨_, h'', (CopyAssignedInputs.EvRel.refl _).append (assumeEnsuresEvents_ins hH hp _
      fun y hy => EntryReads.callFrame_inputs hcf y (List.mem_filter.1 hy).1)⟩
  · intro p b s₀ evs sE hb _ ih hp hinv
    obtain ⟨d', evs', h', hr, hd', hok'⟩ := ih _ _ _ (hH.ok p hp) (hgl hp)
      (.atBlock (frCfg_G (g := gIns) (Q := QI (soleInputs p)) (fun _ => rfl) b))
      ⟨blocksOK_frame (hH.body p hp b hb), hinv⟩
    cases hd'
    exact ⟨evs', .returned (hbody hb) h', hr, fun _ h => by cases h; exact hok'⟩
  · intro p b s₀ evs sE v hb _ ih hp hinv
    obtain ⟨d', evs', h', hr, hd', -⟩ := ih _ _ _ (hH.ok p hp) (hgl hp)
      (.atBlock (frCfg_G (g := gIns) (Q := QI (soleInputs p)) (fun _ => rfl) b))
      ⟨blocksOK_frame (hH.body p hp b hb), hinv⟩
    cases hd'
    exact ⟨evs', .raised (hbody hb) h', hr, fun _ h => nomatch h⟩
  · exact fun c _ _ d _ _ hd hc => ⟨d, [], .refl d, List.Rel₂.nil, hd, hc⟩
  · intro x e y r z _ _ ih ih' ins σ₀ d hok hg hd hc
    obtain ⟨d₁, e₁, h₁, hr₁, hd₁, hc₁⟩ := ih ins σ₀ d hok hg hd hc
    obtain ⟨d₂, e₂, h₂, hr₂, hd₂, hc₂⟩ := ih' ins σ₀ d₁ hok hg hd₁ hc₁
    exact ⟨d₂, _, .step _ _ _ _ _ h₁ h₂, hr₁.append hr₂, hd₂, hc₂⟩
  · exact fun _ ih => ih
  · intro cfg t c cs tr s s' v evs ty h blk hev hx hty hl hh hst ih ins σ₀ d hok hg hd hcf
    rcases hd with _ | ⟨hgr, _ | ⟨hc, hcs⟩⟩
    obtain ⟨hB, hcs₀, hinv⟩ := hcf
    obtain ⟨blk', hl', -, -, hh', -⟩ := hgr t blk hl
    obtain ⟨evs', hev', hr⟩ := ih ins σ₀ _ hc hok hinv
    have hbin : h.binder ∉ ins := (hB t blk hl).2 h (List.mem_of_find?_eq_some hh)
    have hinv' := hkeep hg hev (hcs₀ c (.head _)) hinv
    refine ⟨_, evs', .cmd_caught hev' hx hty hl' (hhf hh' hh) hst, hr, .atBlock hgr, hB,
      fun y hy => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := hinv' y hy
    refine ⟨?_, h₂, h₃⟩
    have hne : y ≠ h.binder := fun he => hbin (he ▸ hy)
    simp only [SemanticStore.update, hne, ite_false]
    exact h₁
  · intro cfg t c cs tr s s' v evs ty th blk hev hx hty hl hh hth ih ins σ₀ d hok hg hd hcf
    rcases hd with _ | ⟨hgr, _ | ⟨hc, hcs⟩⟩
    obtain ⟨blk', hl', -, -, hh', ht'⟩ := hgr t blk hl
    obtain ⟨evs', hev', hr⟩ := ih ins σ₀ _ hc hok hcf.2.2
    exact ⟨_, evs', .cmd_uncaught_throws hev' hx hty hl' (hhf hh' hh) (ht'.trans hth), hr,
      .raised, trivial⟩
  · intro cfg t c cs tr s s' v evs ty blk hev hx hty hl hh hth ih ins σ₀ d hok hg hd hcf
    rcases hd with _ | ⟨hgr, _ | ⟨hc, hcs⟩⟩
    obtain ⟨blk', hl', -, -, hh', ht'⟩ := hgr t blk hl
    obtain ⟨evs', hev', hr⟩ := ih ins σ₀ _ hc hok hcf.2.2
    refine ⟨_, _, ?_, hr.append (CopyAssignedInputs.EvRel.refl _), .returned,
      fun y hy => hkeep hg hev (hcf.2.1 c (.head _)) hcf.2.2 y hy⟩
    rw [← uncaughtEvents_G (g := gIns) hc]
    exact .cmd_uncaught_nothrows hev' hx hty hl' (hhf hh' hh) (ht'.trans hth)
  · intro cfg t lhs args md cs tr s p a n x ty pre y w σ' hfp' hin' ha hn hpre hun hl hst hsafe hu
      ins σ₀ d hok hg hd hcf
    rcases hd with _ | ⟨hgr, _ | ⟨rfl | ⟨_, _, _, _, _, ⟨⟩, -⟩, hcs⟩⟩
    obtain ⟨hB, hcs₀, hinv⟩ := hcf
    refine ⟨_, _, ?_, CopyAssignedInputs.EvRel.refl _, .inBlock hgr hcs, hB,
      fun c hc => hcs₀ c (.tail _ hc), fun z hz => ?_⟩
    · rw [← unwrapEvent_procs (Γ := Γ) (ps := Γ.procedures.map (fun p => renameProc (gIns p) p))]
      exact .unwrapNull (hfp hfp') hin' ha (by rw [ceval_procs]; exact hn)
        (requires_lower hH (hmem hfp') ▸ hpre) (by rw [unwrapFails_procs]; exact hun) hl hst hsafe
        hu
    obtain ⟨h₁, h₂, h₃⟩ := hinv z hz
    subst hl
    obtain ⟨_, _, hfr⟩ := hu
    exact ⟨(hfr z (ne_of_not_mem_name (hcs₀ _ (.head _) z hz))).trans h₁, h₂, h₃⟩
  · intro cfg t f m b hl ins σ₀ d hok hg hd hcf
    rcases hd with ⟨hgr⟩
    obtain ⟨b', hl', hcs, htr, -, -⟩ := hgr t b hl
    refine ⟨_, _, .base (.fetch hl'), List.Rel₂.nil, ?_, hcf.1, (hcf.1 t b hl).1, hcf.2⟩
    show CRel (QI ins) (.inBlock cfg t b.cmds b.transfer _) (.inBlock _ t b'.cmds b'.transfer _)
    rw [htr]; exact .inBlock hgr hcs
  · intro cfg t c cs tr f m m' evs hev ih ins σ₀ d hok hg hd hcf
    rcases hd with _ | ⟨hgr, _ | ⟨hc, hcs⟩⟩
    obtain ⟨hB, hcs₀, hinv⟩ := hcf
    obtain ⟨evs', hev', hr⟩ := ih ins σ₀ _ hc hok hinv
    exact ⟨_, evs', .base (.step_cmd hev'), hr, .inBlock hgr hcs, hB,
      fun c hc => hcs₀ c (.tail _ hc), hkeep hg hev (hcs₀ c (.head _)) hinv⟩
  · intro cfg t c lt lf md f m hcond ins σ₀ d hok hg hd hcf
    rcases hd with _ | ⟨hgr, _ | _⟩
    exact ⟨_, _, .base (.goto_true (by simp only [cortexGuard, ceval_procs]; exact hcond)),
      List.Rel₂.nil, .atBlock hgr, hcf.1, hcf.2.2⟩
  · intro cfg t c lt lf md f m hcond ins σ₀ d hok hg hd hcf
    rcases hd with _ | ⟨hgr, _ | _⟩
    exact ⟨_, _, .base (.goto_false (by simp only [cortexGuard, ceval_procs]; exact hcond)),
      List.Rel₂.nil, .atBlock hgr, hcf.1, hcf.2.2⟩
  · intro cfg t lt lf md f m ins σ₀ d hok hg hd hcf
    rcases hd with _ | ⟨hgr, _ | _⟩
    exact ⟨_, _, .base .nondet_true, List.Rel₂.nil, .atBlock hgr, hcf.1, hcf.2.2⟩
  · intro cfg t lt lf md f m ins σ₀ d hok hg hd hcf
    rcases hd with _ | ⟨hgr, _ | _⟩
    exact ⟨_, _, .base .nondet_false, List.Rel₂.nil, .atBlock hgr, hcf.1, hcf.2.2⟩
  · intro cfg t md f m ins σ₀ d hok hg hd hcf
    rcases hd with _ | ⟨hgr, _ | _⟩
    exact ⟨_, _, .base .finish, List.Rel₂.nil, .returned, hcf.2.2⟩


/-- A conditional refusal that refuses nothing has a false condition and refuses nothing
otherwise. -/
private theorem ite_some_none {c : Prop} [Decidable c] {a : String} {b : Option String}
    (h : (if c then some a else b) = none) : ¬c ∧ b = none := by
  by_cases hc : c
  · simp only [hc, ite_true] at h; cases h
  · simp only [hc, ite_false] at h; exact ⟨hc, h⟩

/-- A program whose procedures `inputsPass` does not refuse (`oldInputsRefusal?`), without
state-reading functions, has the facts `InsHyps`. -/
private theorem insHyps_of {Γ : UnorderedProgram} (hS : Γ.stateFunctions = [])
    (h : ∀ p ∈ Γ.procedures, oldInputsRefusal? (Γ.globals.map (·.1.name)) p = none) :
    InsHyps Γ := by
  have hp : ∀ p ∈ Γ.procedures, (∀ x ∈ p.inputs ++ p.outputs, x.1.isOldIdent = false) ∧
      (∀ y ∈ soleInputs p, ((Γ.globals.map (·.1.name)).contains y.name ||
        (labelOf? (oldIdent y)).isSome) = false) ∧
      (∀ pre ∈ p.requires, decide (oldInputsRen (soleInputs p) pre.cond ≠ pre.cond) = false) ∧
      (lowerOldInputs p).contractReads (Γ.globals.map (·.1.name)) =
        p.contractReads (Γ.globals.map (·.1.name)) ∧
      ∀ b, p.body = some b → ∀ y ∈ soleInputs p, y.name ∉ b.assignedNames ∧
        ∀ h ∈ b.handlers, h.binder ≠ y := fun p hp => by
    have h := h p hp
    simp only [oldInputsRefusal?] at h
    obtain ⟨h1, h⟩ := ite_some_none h
    obtain ⟨h2, h⟩ := ite_some_none h
    obtain ⟨h3, h⟩ := ite_some_none h
    obtain ⟨h4, h⟩ := ite_some_none h
    simp only [Bool.not_eq_true, List.any_eq_false] at h1 h2 h3
    refine ⟨h1, h2, h3, by simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using h4,
      fun b hb => ?_⟩
    rw [hb] at h
    have hc := (ite_some_none h).1
    simp only [List.any_eq_true, not_exists, not_and, Bool.or_eq_true, not_or,
      List.contains_iff_mem, beq_iff_eq] at hc
    exact fun y hy => ⟨(hc y hy).1, fun h hh he => (hc y hy).2 h hh he⟩
  refine ⟨hS, fun p hp' y hy => ⟨?_, ?_⟩, fun p hp' => (hp p hp').1, fun p hp' y hy => ?_,
    fun p hp' pre hpre => ?_, fun p hp' => (hp p hp').2.2.2.1, fun p hp' => (hp p hp').2.2.2.2⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hy).1
    exact (hp p hp').1 x (List.mem_append_left _ hx)
  · simpa using (Bool.or_eq_false_iff.1 ((hp p hp').2.1 y hy)).2
  · simpa using (Bool.or_eq_false_iff.1 ((hp p hp').2.1 y hy)).1
  · exact Decidable.not_not.1 (of_decide_eq_false ((hp p hp').2.2.1 pre hpre))

/-- Programs with the same context have the same language. -/
private theorem cortex_ctx {P P' : Program} (h : P.ctx = P'.ctx) :
    EventLang.cortex P = EventLang.cortex P' := by
  simp only [EventLang.cortex, h]

/-- **`lowerOldInputs` trace-overapproximates its input**: for a program `P` with the facts
`InsHyps` and a program `P'` with the procedures of `P` lowered, from the same initial
environment, every run of `P` from an entry has a run of `P'` from the same entry with events of
conditions of the same values (`EvRel`), and a run that ends has one that ends in the same
environment; the initial environment is well formed for `P'`. -/
private theorem ins_core {P P' : Program} (hH : InsHyps P.ctx) (hP' : P'.ctx = withG P.ctx gIns)
    (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTracesUptoWhen EvRel (· = ·) (· = ·) (EventLang.cortex P)
      (EventLang.cortex P') some (fun _ => True) params params := by
  intro st st' hT _ ρ₀ ρ₀' hρ hwf
  cases hT
  cases hρ
  have hcfg : st.frame.entryCfg P'.ctx ρ₀ = st.frame.entryCfg P.ctx ρ₀ := by
    rw [hP']
    simp only [Frame.entryCfg, Frame.toFr, Frame.procOf, findProcedure_G]
    rw [frCfg_procs (Γ := P.ctx) procConstrained_G]
    cases P.ctx.findProcedure? st.frame.proc <;> rfl
  have hrun : ∀ {τ d}, (EventLang.cortex P).traceStar ((EventLang.cortex P).stmtCfg st ρ₀) τ d →
      ∃ d' τ', (EventLang.cortex P').traceStar ((EventLang.cortex P').stmtCfg st ρ₀) τ' d' ∧
        EvRel τ τ' ∧ ∀ ρ, d = .done ρ → d' = .done ρ := by
    intro τ d htr
    rcases StepProc.run_cases htr with ⟨c', rfl, h'⟩ | ⟨s, evs₁, rfl, h', rfl⟩
    · obtain ⟨d', evs', htr', hr, -⟩ :=
        runs_ins hH h' [] ρ₀.store _ nofun nofun (CRel.refl _ _) (CfgOK.nil _ _)
      rw [← hP', ← hcfg] at htr'
      exact ⟨_, _, StepProc.run_running htr', hr, fun _ h => ProcConfig.noConfusion h⟩
    · obtain ⟨d', evs', htr', hr, hd', -⟩ :=
        runs_ins hH h' [] ρ₀.store _ nofun nofun (CRel.refl _ _) (CfgOK.nil _ _)
      cases hd'
      rw [← hP', ← hcfg] at htr'
      refine ⟨_, _, ?_, hr.append (CopyAssignedInputs.EvRel.refl _), fun _ h => h⟩
      have hens : ensuresEvents P'.ctx = ensuresEvents P.ctx := by rw [hP', ensuresEvents_procs]
      rw [← hens]
      exact StepProc.run_done htr'
  refine ⟨fun cfg τ htr => ?_, fun ρ' τ htr => ?_, fun _ ρ' τ htr => ?_, ?_⟩
  · obtain ⟨d', τ', htr', hr, -⟩ := hrun htr
    exact ⟨d', τ', htr', hr⟩
  rotate_left 2
  · show CortexInitEnvWF P'.ctx params st.frame ρ₀
    rw [hP']; exact initEnvWF_G (g := gIns) hwf
  all_goals
    obtain ⟨d', τ', htr', hr, hd'⟩ := hrun htr
    obtain rfl := hd' ρ' rfl
    exact ⟨ρ', τ', htr', rfl, hr⟩

public section

/-- **`LowerOld.inputsPass` trace-overapproximates its input**, on an unordered and on an ordered
program, with events of conditions of the same values (`EvRel`) and equal environments: from the
same initial environment, every run of the input from an entry has a run of the output from the
same entry whose events are those of the run up to the values of their conditions, and a run that
ends has one that ends in the same environment; the initial environment is well formed for the
output. The pass reads the `old` name of an input that is not an output as the input, which a body
assigns nowhere, and refuses the programs where that may change a value (`oldInputsRefusal?`). -/
theorem lowerOldInputs_overapproximates {prog q : Program} (h : inputsPass.run prog = .ok q)
    (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTracesUptoWhen EvRel (· = ·) (· = ·)
      (EventLang.cortex prog) (EventLang.cortex q) some (fun _ => True) params params := by
  cases prog with
  | unordered Γ =>
    simp only [inputsPass] at h
    split at h
    · cases h
    split at h
    · cases h
    rename_i hS _ hr
    cases h
    have hS' : Γ.stateFunctions = [] := by simpa using hS
    exact ins_core (P := .unordered Γ)
      (P' := .unordered { Γ with procedures := Γ.procedures.map lowerOldInputs })
      (insHyps_of hS' (List.findSome?_eq_none_iff.1 hr)) rfl params
  | ordered q₀ =>
    simp only [inputsPass] at h
    split at h
    · cases h
    rename_i hr
    cases h
    refine ins_core (P := .ordered q₀) (insHyps_of rfl (List.findSome?_eq_none_iff.1 hr)) ?_ params
    simp only [Program.ctx, OrderedProgram.procedures]
    congr 1
    induction q₀.decls with
    | nil => rfl
    | cons d ds ih => cases d <;> simp only [List.map_cons, List.filterMap_cons, ih] <;> rfl

end -- public section

end Cortex.LowerOld
