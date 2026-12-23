/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.InoutArgsProps
public import Strata.Languages.Cortex.TypedRunProps
public import Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.InoutArgs
import all Strata.Languages.Cortex.InoutArgsProps
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.TypedRunProps
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitSim
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCallSim
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsSteps
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsMain
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsBody
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsInitWF
public import Strata.Languages.Cortex.TrivialPassesCorrect
import all Strata.Languages.Cortex.PruneUnreachableCorrect
import Strata.Languages.Cortex.CopyAssignedInputsProps
import all Strata.Languages.Cortex.CopyAssignedInputsSim
import Strata.Languages.Core.InstExprTyping

/-! # The runs of the input of `InoutArgs` simulated by the output's

A run of a body of the input is simulated by a run of its lowering, from a state whose store
agrees with the input's off the temporaries, the names with the prefix `tempPfx`, which the input
does not bind, and binds each temporary of the body to a value of its type (`StRel`). A command
the pass keeps is simulated by itself; a call by its lowering: the reads of arguments into
temporaries, the writes of the arguments to the targets, then the call that passes the targets in
place and the temporaries (`callProc_congr`, `sets_run`). No callee raises
(`runBody_not_raised`).

## Key definitions

- `SimCtx`: the facts about the input the simulation reads.
- `Agree`, `StRel`, `EvRel`, `Rest`, `FrRel`, `CfgRel`.

## Key theorems

- `trace_sim`: the runs of a frame of the input, through blocks, calls and exceptions, are
  simulated, by mutual induction.
-/

namespace Cortex.InoutArgs

open Imperative Lambda Cortex.Sem
open Cortex.HeapExplicit (TypedStore CallArgsTyped step_one ident_ext RunsNormally)

public section

/-! ## The context -/

/-- The output of the pass on `Γ`. -/
@[expose] def lowerProg (Γ : UnorderedProgram) : UnorderedProgram :=
  { Γ with procedures := Γ.procedures.map (lowerProc Γ) }

/-- The relation's context of the input. -/
abbrev Cx (Γ : UnorderedProgram) : UnorderedProgram := (Program.unordered Γ).ctx

/-- The relation's context of the output. -/
abbrev Cx' (Γ : UnorderedProgram) : UnorderedProgram := (Program.unordered (lowerProg Γ)).ctx

/-- The output's context is the input's with the lowered procedures. -/
theorem cx'_eq (Γ : UnorderedProgram) :
    Cx' Γ = { Cx Γ with procedures := (Cx Γ).procedures.map (lowerProc Γ) } := rfl

/-- The facts about the input the simulation reads: it has no globals and no handlers, no
parameter or `init` of a constrained type, it is typed, an in-out input and its output have one
erased type, no name of a procedure, of a constraint or of a witness has the prefix `tempPfx`,
no procedure has `throws`, the pass refuses no call (`CallsOk`), no constraint, computation,
contract or command has a time binder, and there is no state-reading function. -/
structure SimCtx (Γ : UnorderedProgram) : Prop where
  glob : Γ.globals = []
  typed : ProgTyped (Cx Γ) = true
  handlers : ∀ p ∈ Γ.procedures, ∀ b, p.body = some b → b.handlers = []
  params : ∀ p ∈ Γ.procedures, ∀ xt ∈ p.inputs ++ p.outputs, constrainedName? (Cx Γ) xt.2 = none
  inits : ∀ p ∈ Γ.procedures, ∀ b, p.body = some b → ∀ lb ∈ b.cfg.blocks, ∀ x t e md,
    IRCmd.cmd (.init x t e md) ∈ lb.2.cmds → constrainedName? (Cx Γ) t = none
  inout : ∀ p ∈ Γ.procedures, ∀ i j, (i, j) ∈ inoutPositions p → ∀ xi xo,
    p.inputs[i]? = some xi → p.outputs[j]? = some xo → eraseTy (Cx Γ) xi.2 = eraseTy (Cx Γ) xo.2
  names : ∀ n ∈ Γ.procedures.flatMap HeapExplicit.procVarNames ++
    HeapExplicit.constraintVarNames Γ, tempPfx.isPrefixOf n = false
  stamps : ∀ n ∈ Γ.procedures.flatMap HeapExplicit.procVarNames ++
    HeapExplicit.constraintVarNames Γ, (stampVar? n).all (!tempPfx.isPrefixOf ·) = true
  witness : ∀ n ∈ HeapExplicit.witnessVarNames Γ, tempPfx.isPrefixOf n = false
  unwrap : ∀ p, (Cx Γ).findProcedure? nullableValueName = some p → inoutPositions p = []
  throws : ∀ p ∈ Γ.procedures, p.throws = none
  calls : CallsOk Γ
  pure : ∀ c ∈ (Cx Γ).constrained, c.constraint.timePure = true
  bodiesPure : ∀ p ∈ Γ.procedures, ∀ b, p.body = some b → b.computationsTimePure = true
  contractsPure : ∀ p ∈ Γ.procedures, (∀ pre ∈ p.requires, pre.cond.timePure = true) ∧
    (∀ post ∈ p.ensures, post.cond.timePure = true) ∧
    ∀ b, p.body = some b → ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, ∀ e ∈ c.exprs, e.timePure = true
  noState : (Cx Γ).stateFunctions = []

/-! ## Stores and events -/

/-- `σ'` agrees with `σ` off the temporaries. -/
@[expose] def Agree (σ σ' : Store) : Prop := ∀ y, IsTemp y = false → σ' y = σ y

/-- An `old` name (`oldIdent`) is no temporary. -/
theorem oldIdent_notTemp (y : Core.CoreIdent) : IsTemp (oldIdent y) = false := by
  refine Bool.eq_false_iff.2 fun h => ?_
  unfold IsTemp String.isPrefixOf at h
  rw [String.startsWith_string_iff] at h
  simp [tempPfx, oldIdent, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr, String.toList_append] at h

/-- The heap variable is no temporary. -/
theorem heap_notTemp : IsTemp heapIdent = false := by
  refine Bool.eq_false_iff.2 fun h => ?_
  unfold IsTemp String.isPrefixOf at h
  rw [String.startsWith_string_iff] at h
  simp [tempPfx, heapIdent] at h

/-- An expression that names no temporary has the same value in stores that agree off the
temporaries: its erasure reads its variables and the heap variable, which is no temporary. The
program has no state-reading function. -/
theorem eval_agree {Γ : UnorderedProgram} {f : Fac} {σ σ' : Store} (hσ : Agree σ σ') {e : Expr}
    (hSF : Γ.stateFunctions = [])
    (he : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, IsTemp x = false) :
    Core.Expression.eval f σ' (eraseExpr Γ e) = Core.Expression.eval f σ (eraseExpr Γ e) := by
  refine LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun x ty hx => hσ x ?_
  have hx' : x ∈ LocExpr.hfvs e .current Γ.sfReads := (CopyAssignedInputs.getFvars_eraseExpr Γ e
      x).1 (by
    simp only [HasFvars.getFvars]
    rw [getVars_eq_freeVars_idents]
    exact List.mem_map.2 ⟨_, hx, rfl⟩)
  rcases CopyAssignedInputs.hfvs_sfReads_sub_or_old hSF hx' with h | rfl | ⟨t, y, ht, rfl⟩
  · exact he x h
  · exact heap_notTemp
  · exact (StateLabel.ident_eq_oldIdent ht y).elim fun z hz => hz ▸ oldIdent_notTemp z

/-- The output's events are the input's, event by event up to the store of each condition
(`Event.SameValue`). -/
@[expose] def EvRel (evs evs' : Trace Core.Expression) : Prop :=
  List.Rel₂ (Event.SameValue (fun _ => True)) evs evs'

/-- Related events compose. -/
theorem EvRel.append {a a' b b' : Trace Core.Expression} (h : EvRel a a') (h' : EvRel b b') :
    EvRel (a ++ b) (a' ++ b') :=
  HeapExplicit.rel₂_append h h'

/-- The empty traces are related. -/
theorem EvRel.nil : EvRel [] [] := List.Rel₂.nil

/-- An event has the value of itself. -/
theorem sameValue_refl (e : Event Core.Expression) : Event.SameValue (fun _ => True) e e := by
  cases e <;> exact ⟨rfl, rfl, trivial, rfl, rfl, rfl⟩

/-- A trace is related to itself. -/
theorem EvRel.refl (l : Trace Core.Expression) : EvRel l l :=
  List.Rel₂.refl sameValue_refl _

/-- Related traces are related by the pass's trace relation. -/
theorem EvRel.heapTraceRel {τ τ' : Trace Core.Expression} (h : EvRel τ τ') :
    HeapExplicit.heapTraceRel τ τ' := by
  refine HeapExplicit.heapTraceRel_of_HTrace ?_
  induction h with
  | nil => exact .nil
  | cons he _ ih => exact .keep he ih

/-! ## The array types of the output -/

/-- The array types a body mentions, as a membership. -/
private theorem mem_bodyArrayTys {b : Body} {t : LMonoTy} :
    t ∈ bodyArrayTys b ↔ ∃ lb ∈ b.cfg.blocks, ∃ c ∈ lb.2.cmds, t ∈ cmdArrayTys c := by
  simp [bodyArrayTys, List.mem_flatMap]

/-- Each block of the input has its lowering among the lowered blocks, from some names. -/
private theorem mem_lowerBlocks_of (Γ : UnorderedProgram) :
    ∀ {u : List String} {bs : List (Label × LBlock)} {lb : Label × LBlock}, lb ∈ bs →
      ∃ u₀, (lb.1, { lb.2 with cmds := (lowerCmds Γ u₀ lb.2.cmds).2.1 }) ∈ (lowerBlocks Γ u bs).2
  | u, (l, blk) :: bs, lb, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨u, .head _⟩
    · obtain ⟨u₀, h⟩ := mem_lowerBlocks_of Γ (u := (lowerCmds Γ u blk.cmds).2.2) h
      exact ⟨u₀, .tail _ h⟩

/-- The declarations at the entry keep the commands of every block. -/
private theorem withDecls_keeps {b : Body} {ds : List IRCmd} {lb : Label × LBlock}
    (h : lb ∈ b.cfg.blocks) :
    ∃ lb' ∈ (withDecls b ds).cfg.blocks, ∀ c ∈ lb.2.cmds, c ∈ lb'.2.cmds := by
  unfold withDecls
  dsimp only
  split
  · exact ⟨lb, .tail _ h, fun _ hc => hc⟩
  · obtain ⟨l, blk⟩ := lb
    by_cases hc : (l == b.cfg.entry) = true
    · exact ⟨(l, { blk with cmds := ds ++ blk.cmds }), List.mem_map.2 ⟨(l, blk), h, by simp [hc]⟩,
        fun _ h => List.mem_append_right _ h⟩
    · exact ⟨(l, blk), List.mem_map.2 ⟨(l, blk), h, by simp [hc]⟩, fun _ h => h⟩
/-- A command of the group of a lowered call mentions no array type. -/
private theorem groupCmds_arrayTys {sts : List St} {pts : List Pt}
    {lhs : List Core.Expression.Ident} {q : ProcName} {args : List Expr} {md : MD} {c : IRCmd}
    (h : c ∈ groupCmds sts pts lhs q args md) : cmdArrayTys c = [] := by
  simp only [groupCmds, snapPre, groupPre, List.mem_append, List.mem_map,
    List.mem_singleton] at h
  rcases h with (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | rfl <;> rfl

/-- A declaration of the lowered blocks mentions the array types of the type of an input of a
callee. -/
private theorem decl_arrayTys {Γ : UnorderedProgram} {u : List String}
    {bs : List (Label × LBlock)} {c : IRCmd} (hc : c ∈ (lowerBlocks Γ u bs).1) {t : LMonoTy}
    (ht : t ∈ cmdArrayTys c) :
    ∃ q p, Γ.findProcedure? q = some p ∧ t ∈ tysArrayTys (p.inputs.map (·.2)) := by
  obtain ⟨-, -, lhs, q, args, md, p, u₀, -, hp, st, hst, rfl⟩ := (lowerBlocks_names Γ u bs).2.2 c hc
  obtain ⟨⟨k, b, ty⟩, s⟩ := st
  obtain ⟨-, ⟨n, hn⟩, -⟩ := mem_snapPositions (List.of_mem_zip hst).1
  refine ⟨q, p, hp, List.mem_flatMap.2 ⟨ty, List.mem_map.2 ⟨(n, ty), List.mem_of_getElem? hn, rfl⟩,
    ?_⟩⟩
  cases ty
  exact ht

/-- The array types a lowered body mentions: those of the body, and of the types of inputs of
callees; every array type of the body is one of the lowered body. -/
private theorem lowerBody_arrayTys {Γ : UnorderedProgram} {b : Body}
    {t : LMonoTy} :
    (t ∈ bodyArrayTys (lowerBody Γ b) → t ∈ bodyArrayTys b ∨
      ∃ q p, Γ.findProcedure? q = some p ∧ t ∈ tysArrayTys (p.inputs.map (·.2))) ∧
    (t ∈ bodyArrayTys b → t ∈ bodyArrayTys (lowerBody Γ b)) := by
  have hblk : ∀ lb ∈ (lowerBlocks Γ [] b.cfg.blocks).2, ∀ c ∈ lb.2.cmds, t ∈ cmdArrayTys c →
      t ∈ bodyArrayTys b := by
    intro lb hlb c hc ht
    obtain ⟨lb₀, hlb₀, u₀, rfl, -⟩ := mem_lowerBlocks Γ [] b.cfg.blocks lb hlb
    rcases mem_lowerCmds Γ u₀ lb₀.2.cmds c hc with hc | ⟨lhs, q, args, md, p, u₁, -, -, hg⟩
    · exact mem_bodyArrayTys.2 ⟨lb₀, hlb₀, c, hc, ht⟩
    · rw [groupCmds_arrayTys hg] at ht; cases ht
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨lb, hlb, c, hc, ht⟩ := mem_bodyArrayTys.1 h
    rcases mem_lowerBody hlb with hlb | he | ⟨blk, hblk', he⟩
    · exact .inl (hblk lb hlb c hc ht)
    · rw [he] at hc; exact .inr (decl_arrayTys hc ht)
    · rw [he] at hc
      rcases List.mem_append.1 hc with hc | hc
      · exact .inr (decl_arrayTys hc ht)
      · exact .inl (hblk _ hblk' c hc ht)
  · obtain ⟨lb, hlb, c, hc, ht⟩ := mem_bodyArrayTys.1 h
    have hn : ∀ lhs q args md, c ≠ .call lhs q args md := by
      rintro lhs q args md rfl; cases ht
    obtain ⟨u₀, hm⟩ := mem_lowerBlocks_of Γ (u := []) hlb
    have hc' := mem_lowerCmds_of Γ (u := u₀) hc hn
    rw [lowerBody_eq]
    split
    · exact mem_bodyArrayTys.2 ⟨_, hm, c, hc', ht⟩
    · obtain ⟨lb', hlb', hsub⟩ := withDecls_keeps (b := loweredBlocks Γ b)
        (ds := (lowerBlocks Γ [] b.cfg.blocks).1) hm
      exact mem_bodyArrayTys.2 ⟨lb', hlb', c, hsub c hc', ht⟩

/-- The pass keeps the array types of the context. -/
theorem arrayTysKept_lower (Γ : UnorderedProgram) :
    ArrayTysKept (Cx Γ) ((Cx Γ).procedures.map (lowerProc Γ)) := by
  have key : ∀ t, t ∈ ((Cx Γ).procedures.map (lowerProc Γ)).flatMap procArrayTys ↔
      t ∈ (Cx Γ).procedures.flatMap procArrayTys := by
    intro t
    simp only [List.flatMap_map, List.mem_flatMap]
    constructor
    · rintro ⟨p, hp, ht⟩
      simp only [procArrayTys, lowerProc, List.mem_append] at ht
      rcases ht with h | h
      · refine ⟨p, hp, ?_⟩
        simp only [procArrayTys, List.mem_append] at h ⊢
        exact .inl h
      · cases hb : p.body with
        | none => simp [hb] at h
        | some b =>
          simp only [hb, Option.map_some, Option.getD_some] at h
          rcases lowerBody_arrayTys.1 h with h | ⟨q, p₂, hf, h⟩
          · exact ⟨p, hp, by simp [procArrayTys, hb, h]⟩
          · exact ⟨p₂, List.mem_of_find?_eq_some hf, by simp [procArrayTys, h]⟩
    · rintro ⟨p, hp, ht⟩
      refine ⟨p, hp, ?_⟩
      simp only [procArrayTys, lowerProc, List.mem_append] at ht ⊢
      rcases ht with h | h
      · exact .inl h
      · refine .inr ?_
        cases hb : p.body with
        | none => simp [hb] at h
        | some b =>
          simp only [hb, Option.map_some, Option.getD_some] at h ⊢
          exact lowerBody_arrayTys.2 h
  intro t
  simp only [arrayTys, List.mem_eraseDups, List.mem_append, key]

/-! ## Facts about the context -/

namespace SimCtx

variable {Γ : UnorderedProgram}

/-- The output's context erases expressions as the input's. -/
theorem eraseExpr_eq : eraseExpr (Cx' Γ) = eraseExpr (Cx Γ) := by
  rw [cx'_eq]; exact eraseExpr_procs

/-- The output's context erases types as the input's. -/
theorem eraseTy_eq : eraseTy (Cx' Γ) = eraseTy (Cx Γ) := by
  rw [cx'_eq]; exact eraseTy_procs

/-- The output's context erases base commands as the input's. -/
theorem eraseCmd_eq : eraseCmd (Cx' Γ) = eraseCmd (Cx Γ) := by
  rw [cx'_eq]; exact eraseCmd_procs

/-- The output's context evaluates as the input's. -/
theorem ceval_eq : ceval (Cx' Γ) = ceval (Cx Γ) := by
  rw [cx'_eq]; exact ceval_procs

/-- The output's context reads the entry values of postconditions as the input's. -/
theorem entryOld_eq : entryOld (Cx' Γ) = entryOld (Cx Γ) := (rfl)

/-- The output's context gives values the classes the input's gives them. -/
theorem semDynType_eq : semDynType (Cx' Γ) = semDynType (Cx Γ) := (rfl)

/-- The output's context has the composites of the input's. -/
theorem findComposite_eq : (Cx' Γ).findComposite? = (Cx Γ).findComposite? := (rfl)

/-- The output's context has the fields of the input's. -/
theorem findField_eq : (Cx' Γ).findField? = (Cx Γ).findField? := (rfl)

/-- The output's context types the fields as the input's. -/
theorem fieldMonoTy_eq : fieldMonoTy (Cx' Γ) = fieldMonoTy (Cx Γ) := by
  rw [cx'_eq]; exact fieldMonoTy_procs

/-- The output's context has the subtyping of the input's. -/
theorem isSubtypeTy_eq : (Cx' Γ).isSubtypeTy = (Cx Γ).isSubtypeTy := by
  rw [cx'_eq]; exact isSubtypeTy_procs

/-- The output's context reads fields with the events of the input's. -/
theorem readEvents_eq : readEvents (Cx' Γ) = readEvents (Cx Γ) := by
  rw [cx'_eq]; exact readEvents_procs

/-- The output's context writes the fields of an allocation as the input's. -/
theorem newWrites_eq : NewWrites (Cx' Γ) = NewWrites (Cx Γ) := by
  rw [cx'_eq]; exact newWrites_procs

/-- The output's context gives a new object the fields the input's gives it. -/
theorem newFields_eq : newFields (Cx' Γ) = newFields (Cx Γ) := by
  rw [cx'_eq]; exact newFields_procs

/-- The output's context tests types as the input's. -/
theorem typeTest_eq : TypeTest (Cx' Γ) = TypeTest (Cx Γ) := by
  rw [cx'_eq]; exact typeTest_procs

/-- The output's context tests components as the input's. -/
theorem componentTest_eq : ComponentTest (Cx' Γ) = ComponentTest (Cx Γ) := by
  rw [cx'_eq]; exact componentTest_procs

/-- The output's context gives values the types the input's gives them. -/
theorem semDynTy_eq : semDynTy (Cx' Γ) = semDynTy (Cx Γ) := (rfl)

/-- The output's context erases monotypes as the input's. -/
theorem eraseMono_eq : eraseMono (Cx' Γ) = eraseMono (Cx Γ) := by
  rw [cx'_eq]; exact eraseMono_procs

/-- The output's context reads the names the input's reads at each read key. -/
theorem sfReads_eq : (Cx' Γ).sfReads = (Cx Γ).sfReads := by
  rw [cx'_eq]; exact sfReads_procs

/-- The output's context checks indices as the input's. -/
theorem boundsEvents_eq : boundsEvents (Cx' Γ) = boundsEvents (Cx Γ) := by
  rw [cx'_eq]; exact boundsEvents_procs

/-- The output's context checks lengths as the input's. -/
theorem negLenEvents_eq : negLenEvents (Cx' Γ) = negLenEvents (Cx Γ) := by
  rw [cx'_eq]; exact negLenEvents_procs

/-- The output's context lists the initialized fields of an allocation as the input's. -/
theorem listedFields_eq : listedFields (Cx' Γ) = listedFields (Cx Γ) := by
  rw [cx'_eq]; exact listedFields_procs

/-- The output's context inhabits element types as the input's. -/
theorem elemInhabited_eq : ElemInhabited (Cx' Γ) = ElemInhabited (Cx Γ) := by
  rw [cx'_eq]; exact elemInhabited_procs

/-- The output's context fails unwraps as the input's. -/
theorem unwrapFails_eq : UnwrapFails (Cx' Γ) = UnwrapFails (Cx Γ) := by
  rw [cx'_eq]; exact unwrapFails_procs

/-- The output's context gives a failed unwrap the event the input's gives it. -/
theorem unwrapEvent_eq : unwrapEvent (Cx' Γ) = unwrapEvent (Cx Γ) := by
  rw [cx'_eq]; exact unwrapEvent_procs

/-- The output's context gives checks the events the input's gives them. -/
theorem checkEvents_eq : checkEvents (Cx' Γ) = checkEvents (Cx Γ) := by
  rw [cx'_eq]; exact checkEvents_procs

/-- The output's context gives checks of states the events the input's gives them. -/
theorem stateCheckEvents_eq : stateCheckEvents (Cx' Γ) = stateCheckEvents (Cx Γ) := by
  rw [cx'_eq]; exact stateCheckEvents_procs

/-- The output's context checks values of a type as the input's. -/
theorem checkOf_eq : checkOf (Cx' Γ) = checkOf (Cx Γ) := by
  rw [cx'_eq]; rfl

/-- An array type of the input's context is one of the output's. -/
theorem arrayTys_mem {t : LMonoTy} (h : t ∈ arrayTys (Cx Γ)) : t ∈ arrayTys (Cx' Γ) := by
  rw [cx'_eq]; exact (arrayTysKept_lower Γ t).2 h

/-- The output's context closes heaps as the input's. -/
theorem heapClosed_eq : HeapClosed (Cx' Γ) = HeapClosed (Cx Γ) := by
  rw [cx'_eq]; exact heapClosed_procs (arrayTysKept_lower Γ)

/-- The output's context tags heaps as the input's. -/
theorem wellTagged_eq : WellTagged (Cx' Γ) = WellTagged (Cx Γ) := (rfl)

/-- The output's context checks the constraints of written values as the input's. -/
theorem checkedConstraint_eq : CheckedConstraint (Cx' Γ) = CheckedConstraint (Cx Γ) := by
  rw [cx'_eq]; exact checkedConstraint_procs

/-- The output's context constrains the fields of objects as the input's. -/
theorem objConstrained_eq : ObjConstrained (Cx' Γ) = ObjConstrained (Cx Γ) := by
  rw [cx'_eq]; exact objConstrained_procs

/-- The output's context bounds the heaps of abstract calls as the input's. -/
theorem cortexGrows_eq : CortexGrows (Cx' Γ) = CortexGrows (Cx Γ) := by
  rw [cx'_eq]; exact cortexGrows_procs (arrayTysKept_lower Γ)

/-- The output's context has the procedures of the input's, lowered. -/
theorem findProcedure_eq (n : ProcName) :
    (Cx' Γ).findProcedure? n = ((Cx Γ).findProcedure? n).map (lowerProc Γ) := by
  simp only [cx'_eq, UnorderedProgram.findProcedure?, List.find?_map]
  rfl

/-- The output's context dispatches as the input's. -/
theorem dispatch_eq : (Cx' Γ).dispatch = (Cx Γ).dispatch := by
  rw [cx'_eq]
  refine dispatch_procs fun n => ?_
  rw [← cx'_eq, findProcedure_eq, Option.isSome_map]

/-- The output's context reads the constrained parameters of a callee as the input's. -/
theorem procConstrained_eq : procConstrained (Cx' Γ) = procConstrained (Cx Γ) := by
  funext q
  simp only [procConstrained, cx'_eq, ← List.map_reverse, List.find?_map]
  have hpred : ((fun x : Procedure => x.name == q) ∘ lowerProc Γ) = fun x => x.name == q := rfl
  rw [hpred]
  cases (Cx Γ).procedures.reverse.find? (·.name == q) <;> rfl

/-- The output's context checks commands as the input's. -/
theorem checkedCmd_eq : checkedCmd (Cx' Γ) = checkedCmd (Cx Γ) := by
  rw [cx'_eq]; exact checkedCmd_procs (by rw [← cx'_eq]; exact procConstrained_eq)

/-- The output's context reads the summary of an exception as the input's. -/
theorem raiseSummary_eq : raiseSummary (Cx' Γ) = raiseSummary (Cx Γ) := by
  have hcs : ∀ q, raiseSummary.callSummary (Cx' Γ) q = raiseSummary.callSummary (Cx Γ) q := by
    intro q
    unfold raiseSummary.callSummary
    rw [findProcedure_eq]
    cases (Cx Γ).findProcedure? q <;> rfl
  funext c
  cases c with
  | cmd c => cases c <;> rfl
  | call lhs q args md => exact hcs q
  | virtualCall lhs o m args md => exact hcs _
  | _ => rfl

/-- A call passes no global in the input's context. -/
theorem callGlobals_nil (hc : SimCtx Γ) (p : Procedure) : callGlobals (Cx Γ) p = [] := by
  simp [callGlobals, show (Cx Γ).globals = [] from hc.glob]

/-- A call passes no global in the output's context. -/
theorem callGlobals_nil' (hc : SimCtx Γ) (p : Procedure) : callGlobals (Cx' Γ) p = [] := by
  simp [callGlobals, show (Cx' Γ).globals = [] from hc.glob]

/-- No callee has a constrained parameter. -/
theorem procConstrained_none (hc : SimCtx Γ) (q : ProcName) :
    (∀ t ∈ (procConstrained (Cx Γ) q).1, t = none) ∧
        ∀ t ∈ (procConstrained (Cx Γ) q).2, t = none := by
  unfold procConstrained
  split
  · rename_i p hp
    have hmem : p ∈ Γ.procedures := List.mem_reverse.1 (List.mem_of_find?_eq_some hp)
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨xt, hxt, rfl⟩ := List.mem_map.1 ht
      exact hc.params p hmem xt (List.mem_append_left _ hxt)
    · obtain ⟨xt, hxt, rfl⟩ := List.mem_map.1 ht
      exact hc.params p hmem xt (List.mem_append_right _ hxt)
  · exact ⟨nofun, nofun⟩

/-- A call checks no constraint before it. -/
theorem callPreChecks_nil (hc : SimCtx Γ) (q : ProcName) (args : List Expr) (md : MD) :
    callPreChecks (Cx Γ) q args md = [] := by
  refine List.flatMap_eq_nil_iff.2 fun ⟨t?, a⟩ hm => ?_
  rw [(hc.procConstrained_none q).1 t? (List.of_mem_zip hm).1]

/-- A call checks no constraint after it, for a frame without constrained variables. -/
theorem callPostChecks_nil (hc : SimCtx Γ) (lhs : List Core.Expression.Ident) (q : ProcName)
    (md : MD) : callPostChecks (Cx Γ) [] lhs q md = [] := by
  have hn : ∀ a ∈ (procConstrained (Cx Γ) q).2.zip lhs, a.1 = none := fun a ha =>
    (hc.procConstrained_none q).2 _ (List.of_mem_zip ha).1
  unfold callPostChecks
  dsimp only
  split <;> simp only [List.map_eq_nil_iff, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] <;>
    exact fun a ha => by rw [hn a ha]; exact ⟨rfl, rfl⟩

end SimCtx

/-! ## Commands that name no temporary -/

/-- The variable of the name `x` at a time stamp (`stampVar?`), if it has one, is no temporary:
the store of a check reads related values at `x` in related states. -/
@[expose] def StampOk (x : Core.Expression.Ident) : Prop :=
  (stampVar? x.name).all (!tempPfx.isPrefixOf ·) = true

/-- The variable of a name whose stamp variable is no temporary is no temporary. -/
theorem StampOk.notTemp {x z : Core.Expression.Ident} (h : StampOk x)
    (hz : stampVar? x.name = some z.name) : IsTemp z = false := by
  unfold StampOk at h
  rw [hz] at h
  simpa [IsTemp] using h

/-- The heap variable has no variable at a time stamp. -/
theorem stampOk_heap : StampOk heapIdent := by
  unfold StampOk stampVar?
  rw [show labelOf? ⟨heapIdent.name, ()⟩ = none from rfl,
    show oldOf? ⟨heapIdent.name, ()⟩ = none from rfl]
  rfl

/-- A name of a procedure or a constraint of `Γ` has no temporary at a time stamp. -/
theorem SimCtx.stampOk {Γ : UnorderedProgram} (hc : SimCtx Γ) {x : Core.Expression.Ident}
    (hx : x.name ∈ Γ.procedures.flatMap HeapExplicit.procVarNames ++
      HeapExplicit.constraintVarNames Γ) : StampOk x :=
  hc.stamps _ hx

/-- The command `c` names no temporary, in its expressions, its updated and its declared
variables, its expressions have no time binder, and the variables of its expressions and its
updated variables at the time stamps are no temporaries (`StampOk`). -/
@[expose] def COK (c : IRCmd) : Prop :=
  (∀ e ∈ c.exprs, ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, IsTemp x = false) ∧
  (∀ x ∈ c.updated, IsTemp x = false) ∧ (∀ x ∈ c.declared, IsTemp x = false) ∧
  c.exprs.all (·.timePure) = true ∧
  (∀ e ∈ c.exprs, ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, StampOk x) ∧
  ∀ x ∈ c.updated, StampOk x

/-- The expressions of a command that names no temporary have no time binder. -/
theorem COK.pure {c : IRCmd} (h : COK c) : ∀ e ∈ c.exprs, e.timePure = true :=
  List.all_eq_true.1 h.2.2.2.1

mutual
/-- A free variable of an expression is one of its variables (`LocExpr.fvs`). -/
theorem LocExpr.mem_fvs_of_freeVars : ∀ (e : Expr) x, x ∈ e.freeVars → x.1 ∈ LocExpr.fvs e
  | .const _ _, x, h | .op _ _ _, x, h | .bvar _ _, x, h => by simp at h
  | .read m l ty, x, h => Location.mem_fvs_of_freeVars m ty l x h
  | .abs _ _ _ b, x, h => by
    simpa using LocExpr.mem_fvs_of_freeVars b x (by simpa using h)
  | .quant _ _ _ _ a b, x, h => by
    simp only [LExpr.freeVars_quant, List.mem_append] at h
    simp only [LocExpr.fvs, LExpr.getVars_quant, List.mem_append]
    exact h.imp (LocExpr.mem_fvs_of_freeVars a x) (LocExpr.mem_fvs_of_freeVars b x)
  | .app _ a b, x, h => by
    simp only [LExpr.freeVars_app, List.mem_append] at h
    simp only [LocExpr.fvs, LExpr.getVars_app, List.mem_append]
    exact h.imp (LocExpr.mem_fvs_of_freeVars a x) (LocExpr.mem_fvs_of_freeVars b x)
  | .ite _ c t e, x, h => by
    simp only [LExpr.freeVars_ite, List.mem_append] at h
    simp only [LocExpr.fvs, LExpr.getVars_ite, List.mem_append]
    exact h.imp (Or.imp (LocExpr.mem_fvs_of_freeVars c x) (LocExpr.mem_fvs_of_freeVars t x))
      (LocExpr.mem_fvs_of_freeVars e x)
  | .eq _ a b, x, h => by
    simp only [LExpr.freeVars_eq, List.mem_append] at h
    simp only [LocExpr.fvs, LExpr.getVars_eq, List.mem_append]
    exact h.imp (LocExpr.mem_fvs_of_freeVars a x) (LocExpr.mem_fvs_of_freeVars b x)
/-- A free variable of the read of a location is one of the read's variables. -/
theorem Location.mem_fvs_of_freeVars (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    ∀ (l : Location) x, x ∈ (LExpr.read m l ty : Expr).freeVars →
      x.1 ∈ LocExpr.fvs (.read m l ty)
  | .var y, x, h => by
    simp only [HeapExplicit.LocExpr.freeVars_read_var, List.mem_singleton] at h
    subst h
    simp [LocExpr.fvs, LocShape.vars, Location.selfVars]
  | .field r _, x, h => by
    simp only [HeapExplicit.LocExpr.freeVars_read_field] at h
    simpa using LocExpr.mem_fvs_of_freeVars r x h
  | .elem a i, x, h => by
    simp only [HeapExplicit.LocExpr.freeVars_read_elem, List.mem_append] at h
    simp only [LocExpr.fvs_read_elem, List.mem_append]
    exact h.imp (LocExpr.mem_fvs_of_freeVars a x) (LocExpr.mem_fvs_of_freeVars i x)
  | .stateAt e _, x, h => by
    simp only [HeapExplicit.LocExpr.freeVars_read_stateAt] at h
    simpa using LocExpr.mem_fvs_of_freeVars e x h
end

/-- A free variable of an expression is one of its variables. -/
private theorem mem_getFvars {e : Expr} {x : Core.Expression.Ident} {ty : Option LMonoTy}
    (h : (x, ty) ∈ e.freeVars) : x ∈ HasFvars.getFvars (P := CortexExpression) e :=
  LocExpr.mem_fvs_of_freeVars e (x, ty) h

/-- A variable the erasure of a constraint reads other than the heap is among its variables
(`HeapExplicit.constraintVarNames`). -/
private theorem mem_constraintVars {c : ConstrainedDecl} {y : Core.Expression.Ident}
    (hy : y ∈ LocExpr.hfvs c.constraint) (hne : y ≠ heapIdent) :
    y ∈ c.binder :: (LocExpr.hfvs c.constraint).filter (· != heapIdent) :=
  List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hy, by simpa using hne⟩)

/-- A variable of a constraint the relation checks (`semConstrained`) is no temporary. -/
theorem SimCtx.semConstraint_ok {Γ : UnorderedProgram} (hc : SimCtx Γ) {c : ConstrainedDecl}
    (hcm : c ∈ semConstrained (Cx Γ)) {y : Core.Expression.Ident} {ty : Option LMonoTy}
    (hy : (y, ty) ∈ c.constraint.freeVars) : IsTemp y = false := by
  have hn : ∀ c₀ ∈ (Cx Γ).constrained,
      ∀ y ∈ c₀.binder :: LocExpr.hfvs c₀.constraint, IsTemp y = false := fun c₀ h y hy => by
    by_cases hne : y = heapIdent
    · rw [hne]; exact heap_notTemp
    · refine hc.names _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨c₀, h,
        List.mem_map.2 ⟨y, ?_, rfl⟩⟩))
      rcases List.mem_cons.1 hy with rfl | hy
      · exact List.mem_cons_self
      · exact mem_constraintVars hy hne
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hcm
  split at hy
  · rcases HeapExplicit.freeVars_classAlloc _ _ _ _ hy with hy | h | h
    · exact hn c₀ hc₀ y
        (.tail _ (HeapExplicit.LocExpr.mem_hfvs_of_freeVars _ _ (hc.pure c₀ hc₀) hy))
    · change y = _ at h
      rw [h]
      exact heap_notTemp
    · change y.name = _ at h
      simpa [IsTemp, h] using hn c₀ hc₀ _ (.head _)
  · exact hn c₀ hc₀ y (.tail _ (HeapExplicit.LocExpr.mem_hfvs_of_freeVars _ _ (hc.pure c₀ hc₀) hy))

/-- A variable of a constraint of `Γ` is no temporary. -/
theorem SimCtx.constraint_ok {Γ : UnorderedProgram} (hc : SimCtx Γ) {c : ConstrainedDecl}
    (hcm : c ∈ (Cx Γ).constrained) {y : Core.Expression.Ident} {ty : Option LMonoTy}
    (hy : (y, ty) ∈ c.constraint.freeVars) : IsTemp y = false := by
  by_cases hne : y = heapIdent
  · rw [hne]; exact heap_notTemp
  · exact hc.names _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨c, hcm,
      List.mem_map.2 ⟨y, mem_constraintVars
        (HeapExplicit.LocExpr.mem_hfvs_of_freeVars _ _ (hc.pure c hcm) hy) hne, rfl⟩⟩))

/-- A variable of a constraint of `Γ` has no temporary at a time stamp. -/
theorem SimCtx.constraint_stamp {Γ : UnorderedProgram} (hc : SimCtx Γ) {c : ConstrainedDecl}
    (hcm : c ∈ (Cx Γ).constrained) {y : Core.Expression.Ident} {ty : Option LMonoTy}
    (hy : (y, ty) ∈ c.constraint.freeVars) : StampOk y := by
  by_cases hne : y = heapIdent
  · rw [hne]; exact stampOk_heap
  · exact hc.stampOk (List.mem_append_right _ (List.mem_flatMap.2 ⟨c, hcm,
      List.mem_map.2 ⟨y, mem_constraintVars
        (HeapExplicit.LocExpr.mem_hfvs_of_freeVars _ _ (hc.pure c hcm) hy) hne, rfl⟩⟩))

/-- The predicate of a constrained type of `L`, whose constraints name only variables `P`
admits, on an expression that names only such variables names only such variables. -/
theorem predOff {P : Core.Expression.Ident → Prop} {L : List ConstrainedDecl}
    (hL : ∀ c ∈ L, ∀ y ty, (y, ty) ∈ c.constraint.freeVars → P y)
    {n : String} {e : Expr} {b : Bool} {p : Expr} (hp : pred L n e b = some p)
    (he : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, P x) :
    ∀ x ∈ HasFvars.getFvars (P := CortexExpression) p, P x := by
  intro x hx
  obtain ⟨ty, hy⟩ := HeapExplicit.LocExpr.freeVars_of_mem_fvs p hx
  obtain ⟨a, ha, hya⟩ := HeapExplicit.conjoin_freeVars _ hp _ hy
  obtain ⟨⟨fr, ae⟩, ha', rfl⟩ := List.mem_map.mp ha
  obtain ⟨c, hcm, hae⟩ := HeapExplicit.atomsFuel_mem L e _ n _ (List.mem_filter.mp ha').1
  simp only at hae
  subst hae
  rcases HeapExplicit.substFvars_freeVars_sub _ _ _ hya with h | ⟨q, hq, hx'⟩
  · exact hL c hcm _ _ h
  · simp only [List.mem_singleton] at hq
    subst hq
    exact he x (mem_getFvars hx')

/-- A variable of a constraint the relation checks (`semConstrained`) has no temporary at a time
stamp. -/
theorem SimCtx.semConstraint_stamp {Γ : UnorderedProgram} (hc : SimCtx Γ) {c : ConstrainedDecl}
    (hcm : c ∈ semConstrained (Cx Γ)) {y : Core.Expression.Ident} {ty : Option LMonoTy}
    (hy : (y, ty) ∈ c.constraint.freeVars) : StampOk y := by
  have hn : ∀ c₀ ∈ (Cx Γ).constrained,
      ∀ y ∈ c₀.binder :: LocExpr.hfvs c₀.constraint, StampOk y := fun c₀ h y hy => by
    by_cases hne : y = heapIdent
    · rw [hne]; exact stampOk_heap
    · refine hc.stampOk (List.mem_append_right _ (List.mem_flatMap.2 ⟨c₀, h,
        List.mem_map.2 ⟨y, ?_, rfl⟩⟩))
      rcases List.mem_cons.1 hy with rfl | hy
      · exact List.mem_cons_self
      · exact mem_constraintVars hy hne
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hcm
  split at hy
  · rcases HeapExplicit.freeVars_classAlloc _ _ _ _ hy with hy | h | h
    · exact hn c₀ hc₀ y
        (.tail _ (HeapExplicit.LocExpr.mem_hfvs_of_freeVars _ _ (hc.pure c₀ hc₀) hy))
    · change y = _ at h
      rw [h]
      exact stampOk_heap
    · change y.name = _ at h
      simpa [StampOk, h] using hn c₀ hc₀ _ (.head _)
  · exact hn c₀ hc₀ y (.tail _ (HeapExplicit.LocExpr.mem_hfvs_of_freeVars _ _ (hc.pure c₀ hc₀) hy))

/-- A check of a constraint on an expression that names no temporary names none. -/
theorem SimCtx.checkOf_ok {Γ : UnorderedProgram} (hc : SimCtx Γ) {a : Bool} {t : String} {e : Expr}
    {md : MD} (he : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, IsTemp x = false)
    (hs : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, StampOk x)
    (hp : e.timePure = true) : ∀ c ∈ checkOf (Cx Γ) a t e md, COK (.cmd c) := by
  intro c hcm
  simp only [checkOf] at hcm
  split at hcm
  · cases hcm
  · rename_i q hq
    have hq' := predOff (fun _ h _ _ => hc.semConstraint_ok h) hq he
    have hqs := predOff (fun _ h _ _ => hc.semConstraint_stamp h) hq hs
    have hqp := HeapExplicit.pred_timePure
      (fun _ h => HeapExplicit.timePure_semConstrained_of hc.pure h) hq hp
    split at hcm <;> simp only [List.mem_singleton] at hcm <;> subst hcm <;>
      exact ⟨fun e' he' => by
          simp only [IRCmd.exprs, List.mem_singleton] at he'; subst he'; exact hq',
        nofun, nofun, by simpa [IRCmd.exprs] using hqp, fun e' he' => by
          simp only [IRCmd.exprs, List.mem_singleton] at he'; subst he'; exact hqs, nofun⟩

/-- The assumption at a read of an expression that names no temporary names none. -/
theorem SimCtx.readCheckOf_ok {Γ : UnorderedProgram} (hc : SimCtx Γ) {t : String} {e : Expr}
    {md : MD} (he : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, IsTemp x = false)
    (hs : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, StampOk x)
    (hp : e.timePure = true) : ∀ c ∈ readCheckOf (Cx Γ) t e md, COK (.cmd c) := by
  intro c hcm
  obtain ⟨u, -, hcm⟩ := mem_readCheckOf hcm
  exact hc.checkOf_ok he hs hp c hcm

/-- The check of a cast of an expression that names no temporary names none. -/
theorem SimCtx.castCheckOf_ok {Γ : UnorderedProgram} (hc : SimCtx Γ) {t : String} {e : Expr}
    {md : MD} (he : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, IsTemp x = false)
    (hs : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, StampOk x)
    (hp : e.timePure = true) (mode : CastMode) :
    ∀ c ∈ castCheckOf (Cx Γ) mode t e md, COK (.cmd c) := by
  cases mode
  · exact hc.checkOf_ok he hs hp
  · exact hc.readCheckOf_ok he hs hp

/-- An initializer found in a list is one of its expressions. -/
theorem lookup_mem {r : FieldRef} {e : Expr} :
    ∀ {inits : List (FieldRef × Expr)}, inits.lookup r = some e → e ∈ inits.map Prod.snd
  | [], h => by cases h
  | (a, e') :: inits, h => by
    simp only [List.lookup_cons] at h
    split at h
    · cases h; exact .head _
    · exact .tail _ (lookup_mem h)

/-- The checks a command of a frame without constrained variables runs with name no temporary
when the command names none. -/
theorem SimCtx.checkedCmd_ok {Γ : UnorderedProgram} (hc : SimCtx Γ) {c : IRCmd} (hok : COK c) :
    ∀ c' ∈ checkedCmd (Cx Γ) [] c, COK c' := by
  intro c' hc'
  have hx : ∀ {P : Core.Expression.Ident → Prop} (x : Core.Expression.Ident), P x →
      ∀ y ∈ HasFvars.getFvars (P := CortexExpression) (mkFvar x.name), P y := by
    intro P x hx y hy
    have hy2 : y ∈ LocExpr.fvs (mkFvar x.name) := hy
    have hy' : y = ⟨x.name, ()⟩ := by simpa [mkFvar, LocShape.vars, Location.selfVars] using hy2
    subst hy'; exact hx
  cases c with
  | cmd b =>
    have hb : ∀ c₀, checkedBaseCmd (Cx Γ) [] c₀ = [c₀] := fun c₀ => by
      unfold checkedBaseCmd; split <;> rfl
    generalize hcb : IRCmd.cmd b = cb at hc' hok
    unfold checkedCmd at hc'
    split at hc' <;> (try (cases hcb; done))
    · split at hc'
      · simp only [checkVar, List.lookup, List.mem_cons, List.mem_map] at hc'
        rcases hc' with rfl | ⟨b, hb, rfl⟩
        · exact hok
        · rcases List.mem_append.1 hb with hb | hb
          · exact hc.readCheckOf_ok (hx _ (hok.2.1 _ (by simp [IRCmd.updated, Location.assigned])))
              (hx _ (hok.2.2.2.2.2 _ (by simp [IRCmd.updated, Location.assigned]))) rfl b hb
          · simp at hb
      · simp only [List.mem_singleton] at hc'; subst hc'; exact hok
    · split at hc'
      · rcases List.mem_append.1 hc' with hb | hb
        · obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hb
          exact hc.checkOf_ok (hok.1 _ (by simp [IRCmd.exprs]))
            (hok.2.2.2.2.1 _ (by simp [IRCmd.exprs])) (hok.pure _ (by simp [IRCmd.exprs])) b hb'
        · simp only [List.mem_singleton] at hb; subst hb; exact hok
      · simp only [List.mem_singleton] at hc'; subst hc'; exact hok
    · simp only [hb, List.map_cons, List.map_nil, List.mem_singleton] at hc'
      subst hc'; exact hok
    all_goals (simp only [List.mem_singleton] at hc'; subst hc'; exact hok)
  | instanceOf x o t md =>
    simp only [checkedCmd] at hc'
    split at hc'
    · rename_i test htest
      simp only [checkVar, List.lookup, List.map_nil, List.mem_singleton] at hc'
      subst hc'
      obtain ⟨n, -, hp⟩ := Option.bind_eq_some_iff.1 htest
      refine ⟨fun e he => ?_, fun y hy => ?_, nofun, ?_, fun e he => ?_, fun y hy => ?_⟩
      · simp only [IRCmd.exprs, Location.exprs, List.nil_append, List.mem_singleton] at he; subst he
        exact predOff (fun _ h _ _ => hc.constraint_ok h) hp (hok.1 o (by simp [IRCmd.exprs]))
      · simp only [IRCmd.updated, Location.assigned, List.mem_singleton] at hy; subst hy
        exact hok.2.1 _ (by simp [IRCmd.updated])
      · have ho : o.timePure = true := by simpa [IRCmd.exprs] using hok.2.2.2.1
        simpa [IRCmd.exprs, Location.exprs] using HeapExplicit.pred_timePure hc.pure hp ho
      · simp only [IRCmd.exprs, Location.exprs, List.nil_append, List.mem_singleton] at he; subst he
        exact predOff (fun _ h _ _ => hc.constraint_stamp h) hp
          (hok.2.2.2.2.1 o (by simp [IRCmd.exprs]))
      · simp only [IRCmd.updated, Location.assigned, List.mem_singleton] at hy; subst hy
        exact hok.2.2.2.2.2 _ (by simp [IRCmd.updated])
    · simp only [List.mem_singleton] at hc'; subst hc'; exact hok
  | call lhs q args md =>
    simp only [checkedCmd, hc.callPreChecks_nil, hc.callPostChecks_nil, List.map_nil,
      List.nil_append, List.append_nil, List.mem_singleton] at hc'
    subst hc'; exact hok
  | virtualCall lhs o m args md =>
    simp only [checkedCmd, hc.callPostChecks_nil, List.map_nil, List.mem_singleton] at hc'
    subst hc'; exact hok
  | cast x t e mode md =>
    simp only [checkedCmd, checkVar, List.lookup, List.mem_cons, List.mem_map] at hc'
    have hxt : IsTemp x = false := hok.2.1 x (by simp [IRCmd.updated])
    have hxs : StampOk x := hok.2.2.2.2.2 x (by simp [IRCmd.updated])
    rcases hc' with rfl | ⟨b, hb, rfl⟩
    · refine ⟨fun e' he' => ?_, fun y hy => ?_, nofun, ?_, fun e' he' => ?_, fun y hy => ?_⟩
      · simp only [IRCmd.exprs, Location.exprs, List.nil_append, List.mem_singleton] at he'
        rw [he']
        exact hok.1 e (by simp [IRCmd.exprs])
      · simp only [IRCmd.updated, Location.assigned, List.mem_singleton] at hy; subst hy; exact hxt
      · simpa [IRCmd.exprs, Location.exprs] using hok.2.2.2.1
      · simp only [IRCmd.exprs, Location.exprs, List.nil_append, List.mem_singleton] at he'
        rw [he']
        exact hok.2.2.2.2.1 e (by simp [IRCmd.exprs])
      · simp only [IRCmd.updated, Location.assigned, List.mem_singleton] at hy; subst hy; exact hxs
    · rcases List.mem_append.1 hb with hb | hb
      · exact hc.castCheckOf_ok (hx x hxt) (hx x hxs) rfl mode b hb
      · simp at hb
  | readElem x a i ety md =>
    obtain ⟨vs, m⟩ := ety
    have hxt : IsTemp x = false := hok.2.1 x (by simp [IRCmd.updated])
    have hxs : StampOk x := hok.2.2.2.2.2 x (by simp [IRCmd.updated])
    simp only [checkedCmd, checkVar, List.lookup, List.mem_cons, List.mem_map] at hc'
    rcases hc' with rfl | ⟨b, hb, rfl⟩
    · exact hok
    · rcases List.mem_append.1 hb with hb | hb
      · exact hc.readCheckOf_ok (hx x hxt) (hx x hxs) rfl b hb
      · simp at hb
  | arrayLength x a md | instanceOfComponent x o a md =>
    simp only [checkedCmd, checkVar, List.lookup, List.map_nil, List.mem_singleton] at hc'
    subst hc'; exact hok
  | new x k inits md =>
    simp only [checkedCmd] at hc'
    rcases List.mem_append.1 hc' with hb | hb
    · obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hb
      obtain ⟨⟨r, d⟩, -, hb⟩ := List.mem_flatMap.1 hb'
      cases he : inits.lookup r with
      | none => simp only [he, List.not_mem_nil] at hb
      | some e =>
        simp only [he] at hb
        exact hc.checkOf_ok (hok.1 e (lookup_mem he)) (hok.2.2.2.2.1 e (lookup_mem he))
          (hok.pure e (lookup_mem he)) b hb
    · simp only [List.mem_singleton] at hb; subst hb; exact hok
  | _ => simp only [checkedCmd, List.mem_singleton] at hc'; subst hc'; exact hok

/-! ## The relation of states -/

open CopyAssignedInputs (initState_eq updateState_eq initState_update
    updateState_update storedTy_at)

/-- The typing `tt` of the temporaries of a frame gives types only to temporaries. -/
@[expose] def TtOK (tt : Core.Expression.Ident → Option LMonoTy) : Prop :=
  ∀ y m, tt y = some m → IsTemp y = true

/-- The output's state `s'` simulates the input's `s` for the temporaries typed by `tt`: the same
factory, heap and exception, a store that agrees off the temporaries and binds each temporary of
`tt` to a value of its type, an input store that binds no temporary, and stamps whose recorded
states have the same heap and agree off the temporaries. -/
structure StRel (tt : Core.Expression.Ident → Option LMonoTy) (s s' : CState) : Prop where
  factory : s'.env.factory = s.env.factory
  heap : s'.heap = s.heap
  agree : Agree s.env.store s'.env.store
  free : ∀ y, IsTemp y = true → s.env.store y = none
  temps : ∀ y m, tt y = some m → ∃ v, s'.env.store y = some v ∧ IsOfTy s.env.factory v m
  exn : s'.exn = s.exn
  times : s.times.Rel (EntryVals.AgreeOn (IsTemp · = false)) s'.times

/-- Stamps are related to themselves off the temporaries. -/
theorem stampsRel_refl (T : Stamps) : T.Rel (EntryVals.AgreeOn (IsTemp · = false)) T := by
  refine ⟨⟨rfl, fun _ _ => rfl⟩, fun l => ?_⟩
  cases T.snapshots l
  · exact .none
  · exact .some ⟨rfl, fun _ _ => rfl⟩

/-- Related states with the same new heap are related. -/
theorem StRel.withHeap {tt : Core.Expression.Ident → Option LMonoTy} {s s' : CState}
    (h : StRel tt s s') (hp : SemValue) : StRel tt { s with heap := hp } { s' with heap := hp } :=
  ⟨h.factory, rfl, h.agree, h.free, h.temps, h.exn, h.times⟩

/-- Related states with the same new exception are related. -/
theorem StRel.withExn {tt : Core.Expression.Ident → Option LMonoTy} {s s' : CState}
    (h : StRel tt s s') (e : Option SemValue) :
    StRel tt { s with exn := e } { s' with exn := e } :=
  ⟨h.factory, h.heap, h.agree, h.free, h.temps, rfl, h.times⟩

/-- Writing a value to a name that is no temporary in both states keeps them related. -/
theorem StRel.write {tt : Core.Expression.Ident → Option LMonoTy} (htt : TtOK tt) {s s' : CState}
    (h : StRel tt s s') {x : Core.Expression.Ident} (hx : IsTemp x = false) (v : SemValue) :
    StRel tt { s with env := { s.env with store := s.env.store.update x v } }
      { s' with env := { s'.env with store := s'.env.store.update x v } } := by
  refine ⟨h.factory, h.heap, fun y hy => ?_, fun y hy => ?_, fun y m hm => ?_, h.exn, h.times⟩
  · by_cases hyx : y = x
    · subst hyx; simp [SemanticStore.update]
    · simp only [SemanticStore.update, hyx, ↓reduceIte]; exact h.agree y hy
  · have hyx : y ≠ x := fun he => by rw [he, hx] at hy; cases hy
    simp only [SemanticStore.update, hyx, ↓reduceIte]; exact h.free y hy
  · have hyx : y ≠ x := fun he => by rw [← he, htt y m hm] at hx; cases hx
    simp only [SemanticStore.update, hyx, ↓reduceIte]; exact h.temps y m hm

/-- **A base command of the input is simulated by itself.** From a store that agrees off the
temporaries, a base command that names no temporary runs to
such a store, with events of conditions of the same values; the stores change at most at a name
that is no temporary, by the same value. The program has no state-reading function. -/
theorem baseCmd_sim {Γ : UnorderedProgram} {f : Fac} {σ σ' σ₁ : Store} {c : Cmd CortexExpression}
    (hSF : (Cx Γ).stateFunctions = [])
    {evs : Trace Core.Expression}
    (h : EvalCmdE Core.Expression f σ (eraseCmd (Cx Γ) c) σ₁ evs) (hσ : Agree σ σ')
    (hok : COK (.cmd c)) :
    ∃ σ₁' evs', EvalCmdE Core.Expression f σ' (eraseCmd (Cx' Γ) c) σ₁' evs' ∧
      EvRel evs evs' ∧
      ((σ₁ = σ ∧ σ₁' = σ') ∨ ∃ x v, IsTemp x = false ∧ σ₁ = σ.update x v ∧
        σ₁' = σ'.update x v) := by
  obtain ⟨hexp, hupd, hdec, -⟩ := hok
  rw [SimCtx.eraseCmd_eq]
  have hev : ∀ e, e ∈ IRCmd.exprs (.cmd c) →
      Core.Expression.eval f σ' (eraseExpr (Cx Γ) e) =
          Core.Expression.eval f σ (eraseExpr (Cx Γ) e) :=
    fun e he => eval_agree (hSF := hSF) hσ (hexp e he)
  have hsame : ∀ (l : String) (e : Expr) (md : MetaData Core.Expression)
      (mk : EventArg Core.Expression → Event Core.Expression),
      e ∈ IRCmd.exprs (.cmd c) →
      (mk = Event.check ∨ mk = Event.assume ∨ mk = Event.cover) →
      EvRel
        [mk { factory := f, store := σ, label := l, expr := eraseExpr (Cx Γ) e
              metadata := md }]
        [mk { factory := f, store := σ', label := l, expr := eraseExpr (Cx Γ) e
              metadata := md }] := by
    intro l e md mk he hmk
    rcases hmk with rfl | rfl | rfl <;>
      exact .cons ⟨rfl, rfl, trivial, rfl, rfl, hev e he⟩ .nil
  cases c with
  | init x ty e md =>
    have hx := hdec x (by simp [IRCmd.declared])
    cases e with
    | det e =>
      cases h with
      | eval_init hv hi hty hvar =>
        obtain ⟨hn, rfl⟩ := initState_eq hi
        refine ⟨σ'.update x _, [], ?_, .nil, .inr ⟨x, _, hx, rfl, rfl⟩⟩
        exact .eval_init ((hev e (by simp [IRCmd.exprs])).trans hv)
          (initState_update _ ((hσ x hx).trans hn)) hty hvar
    | nondet =>
      cases h with
      | eval_init_unconstrained hi hty hvar =>
        obtain ⟨hn, rfl⟩ := initState_eq hi
        exact ⟨σ'.update x _, [], .eval_init_unconstrained
          (initState_update _ ((hσ x hx).trans hn)) hty hvar, .nil, .inr ⟨x, _, hx, rfl, rfl⟩⟩
  | set l e md =>
    cases l with
    | field _ _ | elem _ _ | stateAt _ _ =>
      cases h
      exact ⟨σ', _, .eval_assume, .cons ⟨rfl, rfl, trivial, rfl, rfl,
        LExpr.denoteEval_congr _ fun _ _ hx => by simp at hx⟩ .nil, .inl ⟨rfl, rfl⟩⟩
    | var x =>
      have hx := hupd x (by simp [IRCmd.updated, Location.assigned])
      cases e with
      | det e =>
        cases h with
        | eval_set hv hu hst hvar =>
          obtain ⟨hs, rfl⟩ := updateState_eq hu
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
          exact ⟨σ'.update _ _, [], .eval_set
            ((hev e (by simp [IRCmd.exprs, Location.exprs])).trans hv)
            (updateState_update _ ((hσ _ hx).trans hw)) (storedTy_at hst (hσ _ hx)) hvar, .nil,
            .inr ⟨_, _, hx, rfl, rfl⟩⟩
      | nondet =>
        cases h with
        | eval_set_nondet hu hst hvar =>
          obtain ⟨hs, rfl⟩ := updateState_eq hu
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
          exact ⟨σ'.update _ _, [], .eval_set_nondet (updateState_update _ ((hσ _ hx).trans hw))
            (storedTy_at hst (hσ _ hx)) hvar, .nil, .inr ⟨_, _, hx, rfl, rfl⟩⟩
  | assert l e md =>
    cases h
    have hv := hev e (by simp [IRCmd.exprs])
    exact ⟨σ', _, .eval_assert, .cons ⟨rfl, rfl, trivial, rfl, rfl, hv⟩
      (.cons ⟨rfl, rfl, trivial, rfl, rfl, hv⟩ .nil), .inl ⟨rfl, rfl⟩⟩
  | check l e md =>
    cases h
    exact ⟨σ', _, .eval_check, hsame l e _ _ (by simp [IRCmd.exprs]) (.inl rfl), .inl ⟨rfl, rfl⟩⟩
  | assume l e md =>
    cases h
    exact ⟨σ', _, .eval_assume, hsame l e _ _ (by simp [IRCmd.exprs]) (.inr (.inl rfl)),
      .inl ⟨rfl, rfl⟩⟩
  | cover l e md =>
    cases h
    exact ⟨σ', _, .eval_cover, hsame l e _ _ (by simp [IRCmd.exprs]) (.inr (.inr rfl)),
      .inl ⟨rfl, rfl⟩⟩

/-! ## The goals of the simulation -/

/-- A command of the input from `s` is simulated by itself in the output from a related state, to
a related state, which records the same exception. -/
@[expose] def CmdGoal (Γ : UnorderedProgram) (s : CState) (c : IRCmd) (s₁ : CState)
    (evs : Trace Core.Expression) : Prop :=
  ∀ tt s' ann, TtOK tt → COK c → CmdTyped (Cx Γ) ann c →
    TypedStore s.env.factory ann s.env.store →
    WellFormedSemanticEval (P := Core.Expression) s.env.factory → SafeValues s.env.factory →
    HeapApiModel (Cx Γ) s.env.factory → s.Safe (Cx Γ) s.env.factory → StRel tt s s' →
    ∃ s₁' evs', EvalIRCmd (Cx' Γ) s' c s₁' evs' ∧ EvRel evs evs' ∧ StRel tt s₁ s₁'

/-- A call of the input from `s` is simulated by the same call in the output from a related
state, to a related state, which records the same exception. -/
@[expose] def CallGoal (Γ : UnorderedProgram) (s : CState) (lhs : List Core.Expression.Ident)
    (n : ProcName) (args : List Expr) (md : MD) (s₁ : CState) (evs : Trace Core.Expression) :
    Prop :=
  ∀ tt s' ann, TtOK tt → (∀ x ∈ lhs, IsTemp x = false) →
    (∀ e ∈ args, ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, IsTemp x = false) →
    CallArgsTyped (Cx Γ) ann lhs n args → TypedStore s.env.factory ann s.env.store →
    WellFormedSemanticEval (P := Core.Expression) s.env.factory → SafeValues s.env.factory →
    HeapApiModel (Cx Γ) s.env.factory → s.Safe (Cx Γ) s.env.factory → StRel tt s s' →
    ∃ s₁' evs', CallProc (Cx' Γ) s' lhs n args md s₁' evs' ∧ EvRel evs evs' ∧ StRel tt s₁ s₁'

/-- The output's result of a body simulates the input's: both return normally, or both end with
the same exception, in states related for some typing of the temporaries. -/
@[expose] def ResRel : RunResult → RunResult → Prop
  | .returned s, .returned s' => ∃ tt, StRel tt s s'
  | .raised s v, .raised s' v' => v' = v ∧ ∃ tt, StRel tt s s'
  | _, _ => False

/-- A run of a body of a procedure of the input, from a safe entry state that records no
exception and whose store is typed by the body's declarations and binds no temporary, is
simulated by a run of the lowered procedure from the same state, to a related result. -/
@[expose] def BodyGoal (Γ : UnorderedProgram) (p : Procedure) (s₀ : CState)
    (evs : Trace Core.Expression) (r : RunResult) : Prop :=
  ∀ b, p ∈ Γ.procedures → p.body = some b → s₀.exn = none →
    WellFormedSemanticEval (P := Core.Expression) s₀.env.factory → SafeValues s₀.env.factory →
    HeapApiModel (Cx Γ) s₀.env.factory →
    TypedStore s₀.env.factory (HeapExplicit.declAnn (Cx Γ) p b) s₀.env.store →
    s₀.Safe (Cx Γ) s₀.env.factory → (∀ y, IsTemp y = true → s₀.env.store y = none) →
    ∃ r' evs', RunBody (Cx' Γ) (lowerProc Γ p) s₀ evs' r' ∧ EvRel evs evs' ∧ ResRel r r'

/-! ## Commands -/

section Cmds

variable {Γ : UnorderedProgram}

/-- A base command of the input is simulated (`CmdGoal`). The program has no state-reading
function. -/
theorem cmdGoal_base {s s₁ : CState} {c : Cmd CortexExpression} {evs : Trace Core.Expression}
    (hSF : (Cx Γ).stateFunctions = [])
    (h : EvalCState s.env.factory s (eraseCmd (Cx Γ) c) s₁ evs)
    (hsafe : ∀ x v, s₁.env.store x = some v → s.env.store x ≠ some v →
      WriteSafe s.env.factory s.heap v)
    (hr : (eraseCmd (Cx Γ) c).readsHeap = false) (hn : NoLocWrite c)
    (hrd : cmdHasRead c (Cx Γ).sfReads = false ∨ s.env.store heapIdent ≠ none) :
    CmdGoal Γ s (.cmd c) s₁ evs := by
  rintro tt s' ann htt hok - - - - - - hst
  obtain ⟨σ₁, hE, rfl⟩ := evalCState_iff.1 h
  obtain ⟨σ₁', evs', hE', hrel, hw⟩ := baseCmd_sim (hSF := hSF) hE hst.agree hok
  rw [← hst.factory] at hE'
  refine ⟨_, _, .baseState (evalCState_iff.2 ⟨_, hE', rfl⟩) (fun z w hz hzn => ?_)
    (by rw [SimCtx.eraseCmd_eq]; exact hr) hn
    (by rw [hst.agree _ heap_notTemp, SimCtx.sfReads_eq]; exact hrd), hrel, ?_⟩
  · rcases hw with ⟨-, rfl⟩ | ⟨x, v, hx, rfl, rfl⟩
    · exact absurd hz hzn
    · by_cases hzx : z = x
      · subst hzx
        simp only [SemanticStore.update, ↓reduceIte, Option.some.injEq] at hz
        subst hz
        rw [hst.factory, hst.heap]
        refine hsafe z _ (by simp [SemanticStore.update]) fun he => hzn ?_
        exact (hst.agree z hx).trans he
      · simp only [SemanticStore.update, hzx, ↓reduceIte] at hz
        exact absurd hz hzn
  · rcases hw with ⟨rfl, rfl⟩ | ⟨x, v, hx, rfl, rfl⟩
    · exact hst
    · exact hst.write htt hx v

/-- An expression without a time binder that names no temporary, and no name whose variable at a
time stamp is a temporary (`StampOk`), has the same value in the stamped stores (`Stamps.bind`)
of stamps related off the temporaries, from stores that agree off them. The program has no
state-reading function. -/
theorem eval_stamped {Γ₀ : UnorderedProgram} {f : Fac} {T T' : Stamps}
    (hT : T.Rel (EntryVals.AgreeOn (IsTemp · = false)) T') {σ σ' : Store} (hσ : Agree σ σ')
    {e : Expr} (hSF : Γ₀.stateFunctions = []) (hp : e.timePure = true)
    (he : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, IsTemp x = false)
    (hs : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, StampOk x) :
    Core.Expression.eval f (T'.bind σ') (eraseExpr Γ₀ e) =
      Core.Expression.eval f (T.bind σ) (eraseExpr Γ₀ e) := by
  refine LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun x ty hx => ?_
  have hx' : x ∈ LocExpr.hfvs e .current Γ₀.sfReads := (CopyAssignedInputs.getFvars_eraseExpr Γ₀ e
      x).1 (by
    simp only [HasFvars.getFvars]
    rw [getVars_eq_freeVars_idents]
    exact List.mem_map.2 ⟨_, hx, rfl⟩)
  have hxs : IsTemp x = false ∧ StampOk x := by
    rcases CopyAssignedInputs.hfvs_sfReads_sub hSF hp hx' with h | rfl
    · exact ⟨he x h, hs x h⟩
    · exact ⟨heap_notTemp, stampOk_heap⟩
  exact Stamps.bind_agreeOn hT hσ hxs.1 fun z hz => hxs.2.notTemp hz

/-- A check of the input that reads `$heap` is simulated (`CmdGoal`), in the stamped stores with
`$heap` bound to the common heap, which agree at every name the check reads. The program has no
state-reading function. -/
theorem cmdGoal_check {s : CState} {c : Cmd CortexExpression} {σ : Store}
    (hSF : (Cx Γ).stateFunctions = [])
    {evs : Trace Core.Expression} (hr : (eraseCmd (Cx Γ) c).readsHeap = true)
    (h : EvalCmdE Core.Expression s.env.factory (s.checkStore (heapStore s.env.store s.heap))
      (eraseCmd (Cx Γ) c) σ evs) :
    CmdGoal Γ s (.cmd c) s evs := by
  rintro tt s' ann htt hok - - - - - - hst
  have hag : Agree (heapStore s.env.store s.heap) (heapStore s'.env.store s'.heap) :=
    fun y hy => by simp only [Sem.heapStore, hst.agree y hy, hst.heap]
  have hev : ∀ e ∈ (IRCmd.cmd c).exprs, Core.Expression.eval s.env.factory
      (s'.checkStore (heapStore s'.env.store s'.heap)) (eraseExpr (Cx Γ) e) =
      Core.Expression.eval s.env.factory (s.checkStore (heapStore s.env.store s.heap))
        (eraseExpr (Cx Γ) e) :=
    fun e he => eval_stamped hst.times hag hSF (hok.pure e he) (hok.1 e he) (hok.2.2.2.2.1 e he)
  have hc : ∀ l e md, (eraseCmd (Cx Γ) c = .assert l e md ∨ eraseCmd (Cx Γ) c = .check l e md ∨
      eraseCmd (Cx Γ) c = .assume l e md ∨ eraseCmd (Cx Γ) c = .cover l e md) →
      Core.Expression.eval s.env.factory
        (s'.checkStore (heapStore s'.env.store s'.heap)) e =
      Core.Expression.eval s.env.factory (s.checkStore (heapStore s.env.store s.heap)) e := by
    intro l e md hce
    cases c with
    | assert l' b md' | check l' b md' | assume l' b md' | cover l' b md' =>
      simp only [eraseCmd] at hce
      rcases hce with hce | hce | hce | hce <;> cases hce <;> exact hev b (by simp [IRCmd.exprs])
    | init => simp [eraseCmd, Cmd.readsHeap] at hr
    | set l => cases l <;> simp [eraseCmd, Cmd.readsHeap, HasFvars.getFvars] at hr
  obtain ⟨rfl, evs', hE', hrel⟩ := evalCmdE_check_congr h hr hc
  rw [← hst.factory] at hE'
  exact ⟨_, _, .check (by rw [SimCtx.eraseCmd_eq]; exact hr)
    (by rw [SimCtx.eraseCmd_eq]; exact hE'), hrel, hst⟩

/-- The views of related states agree off the temporaries. -/
theorem StRel.view_agree {tt : Core.Expression.Ident → Option LMonoTy} {s s' : CState}
    (hst : StRel tt s s') : Agree s.view s'.view := fun y hy => by
  simp only [CState.view, hst.heap, hst.agree y hy]

/-- A base command of the input that reads a location that is not a variable is simulated
(`CmdGoal`), in the views of the states. The program has no state-reading function. -/
theorem cmdGoal_baseHeap {s : CState} {c : Cmd CortexExpression} {σ₁ : Store}
    (hSF : (Cx Γ).stateFunctions = [])
    {evs : Trace Core.Expression} (hrd : cmdHasRead c (Cx Γ).sfReads = true)
    (hnone : s.env.store heapIdent = none)
    (h : EvalCmdE Core.Expression s.env.factory s.view (eraseCmd (Cx Γ) c) σ₁ evs)
    (hsafe : ∀ x v, σ₁ x = some v → s.view x ≠ some v → WriteSafe s.env.factory s.heap v)
    (hn : NoLocWrite c) (hr : (eraseCmd (Cx Γ) c).readsHeap = false) :
    CmdGoal Γ s (.cmd c) { s with env := { s.env with store := s.unview σ₁ } } evs := by
  rintro tt s' ann htt hok - - - - - - hst
  have hv := hst.view_agree
  obtain ⟨σ₁', evs', hE', hrel, hw⟩ := baseCmd_sim (hSF := hSF) h hv hok
  rw [← hst.factory] at hE'
  refine ⟨_, _, .baseHeap (by rw [SimCtx.sfReads_eq]; exact hrd)
    (by rw [hst.agree _ heap_notTemp]; exact hnone) hE'
    (fun z w hz hzn => ?_) hn (by rw [SimCtx.eraseCmd_eq]; exact hr), hrel,
    ⟨hst.factory, hst.heap, fun y hy => ?_, fun y hy => ?_, fun y m hm => ?_, hst.exn, hst.times⟩⟩
  · rcases hw with ⟨-, rfl⟩ | ⟨x, v, hx, rfl, rfl⟩
    · exact absurd hz hzn
    · by_cases hzx : z = x
      · subst hzx
        simp only [SemanticStore.update, ↓reduceIte, Option.some.injEq] at hz
        subst hz
        rw [hst.factory, hst.heap]
        exact hsafe z _ (by simp [SemanticStore.update]) fun he => hzn ((hv z hx).trans he)
      · simp only [SemanticStore.update, hzx, ↓reduceIte] at hz
        exact absurd hz hzn
  · simp only [CState.unview]
    split
    · exact hst.agree y hy
    · rcases hw with ⟨rfl, rfl⟩ | ⟨x, v, hx, rfl, rfl⟩
      · exact hv y hy
      · by_cases hyx : y = x
        · subst hyx; simp [SemanticStore.update]
        · simp only [SemanticStore.update, hyx, ↓reduceIte]; exact hv y hy
  · have hyh : y ≠ heapIdent := fun he => by rw [he, heap_notTemp] at hy; cases hy
    simp only [CState.unview, hyh, ↓reduceIte]
    rcases hw with ⟨rfl, -⟩ | ⟨x, v, hx, rfl, -⟩
    · simp only [CState.view, hyh, ↓reduceIte]
      exact hst.free y hy
    · have hyx : y ≠ x := fun he => by rw [he, hx] at hy; cases hy
      simp only [SemanticStore.update, hyx, CState.view, hyh, ↓reduceIte]
      exact hst.free y hy
  · have hyh : y ≠ heapIdent := fun he => by
        have := htt y m hm; rw [he, heap_notTemp] at this; cases this
    simp only [CState.unview, hyh, ↓reduceIte]
    rcases hw with ⟨-, rfl⟩ | ⟨x, v, hx, -, rfl⟩
    · simp only [CState.view, hyh, ↓reduceIte]
      exact hst.temps y m hm
    · have hyx : y ≠ x := fun he => by rw [← he, htt y m hm] at hx; cases hx
      simp only [SemanticStore.update, hyx, CState.view, hyh, ↓reduceIte]
      exact hst.temps y m hm

/-- A write of a location of the input that is not a variable is simulated (`CmdGoal`). The program
has no state-reading function. -/
theorem cmdGoal_setLoc {s s₁ : CState} {loc : Location} {rhs : ExprOrNondet CortexExpression}
    (hSF : (Cx Γ).stateFunctions = [])
    {md : MD} (hn : CortexExpression.toIdent? loc = none)
    (h : EvalCLoc (Cx Γ) s.env.factory s (.set loc rhs md) s₁ []) :
    CmdGoal Γ s (.cmd (.set loc rhs md)) s₁ [] := by
  rintro tt s' ann htt hok - - - - - - hst
  have hev : ∀ e, e ∈ IRCmd.exprs (.cmd (.set loc rhs md)) → ∀ {v},
      ceval (Cx Γ) s.env.factory s.view e = some v →
      ceval (Cx' Γ) s'.env.factory s'.view e = some v := fun e he v hv' => by
    rw [SimCtx.ceval_eq, hst.factory, ceval]
    exact (eval_agree (hSF := hSF) hst.view_agree (hok.1 e he)).trans hv'
  have hw : ∀ {v}, CState.WriteLoc (Cx Γ) s.env.factory s loc v s₁ →
      ∃ s₁', CState.WriteLoc (Cx' Γ) s'.env.factory s' loc v s₁' ∧ StRel tt s₁ s₁' := by
    intro v hw
    cases hw with
    | field a b c d e g k =>
      have a' := hev _ (by cases rhs <;> simp [IRCmd.exprs, Location.exprs]) a
      rw [← hst.factory] at b d e g k
      rw [← hst.heap] at b d g
      rw [← SimCtx.fieldMonoTy_eq] at e g
      rw [← SimCtx.checkedConstraint_eq] at k
      exact ⟨_, .field a' b (SimCtx.findField_eq ▸ c) d e g k, hst.withHeap _⟩
  rcases h with hb | ⟨_, he, hwr, hwf⟩ | ⟨_, hwr, hwf⟩
  · exact (EvalCmdStateE.not_set_loc hn hb).elim
  · obtain ⟨s₁', hw', hrel⟩ := hw hwr
    rw [← hst.factory] at hwf
    exact ⟨s₁', [], .setLoc hn (.eval_set_loc hn (hev _ (by simp [IRCmd.exprs]) he) hw' hwf),
      .nil, hrel⟩
  · obtain ⟨s₁', hw', hrel⟩ := hw hwr
    rw [← hst.factory] at hwf
    exact ⟨s₁', [], .setLoc hn (.eval_set_loc_nondet hn hw' hwf), .nil, hrel⟩
/-- A call command of the input is simulated (`CmdGoal`), when its call is (`CallGoal`). -/
theorem cmdGoal_call {s s₁ : CState} {lhs : List Core.Expression.Ident} {n : ProcName}
    {args : List Expr} {md : MD} {evs : Trace Core.Expression}
    (ih : CallGoal Γ s lhs n args md s₁ evs) :
    CmdGoal Γ s (.call lhs n args md) s₁ evs := by
  intro tt s' ann htt hok hty hts hwf hsv hm hsf hst
  obtain ⟨s₁', evs', hcall, hrel, hst'⟩ := ih tt s' ann htt (fun x hx => hok.2.1 x hx)
    (fun e he => hok.1 e he) hty.2.1 hts hwf hsv hm hsf hst
  exact ⟨s₁', evs', .call hcall, hrel, hst'⟩

/-- A write of a value to a name that is no temporary is simulated by the same write, as for an
assignment, to related states with the same heap after. -/
theorem write_sim {tt : Core.Expression.Ident → Option LMonoTy} (htt : TtOK tt)
    {s s' : CState} (hrel : StRel tt s s') {x : Core.Expression.Ident} (hx : IsTemp x = false)
    {w : SemValue} {σ₁ : Store}
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x w)
    (hu : UpdateState Core.Expression s.env.store x w σ₁) :
    ∃ σ₁', HasVal.valueOfStoredTy (P := Core.Expression) s'.env.factory s'.env.store x w ∧
      UpdateState Core.Expression s'.env.store x w σ₁' ∧
      StRel tt { s with env := { s.env with store := σ₁ } }
        { s' with env := { s'.env with store := σ₁' } } := by
  obtain ⟨hs, rfl⟩ := updateState_eq hu
  obtain ⟨u, hu'⟩ := Option.isSome_iff_exists.1 hs
  exact ⟨_, by rw [hrel.factory]; exact storedTy_at hst (hrel.agree x hx),
    updateState_update _ ((hrel.agree x hx).trans hu'), hrel.write htt hx w⟩

/-- An expression of a command that names no temporary has the same value in related states. The
program has no state-reading function. -/
theorem ceval_rel {tt : Core.Expression.Ident → Option LMonoTy} {s s' : CState}
    (hSF : (Cx Γ).stateFunctions = [])
    (hst : StRel tt s s') {e : Expr}
    (he : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, IsTemp x = false) :
    ceval (Cx' Γ) s'.env.factory s'.env.store e = ceval (Cx Γ) s.env.factory s.env.store e := by
  rw [SimCtx.ceval_eq, hst.factory, ceval]
  exact eval_agree (hSF := hSF) hst.agree he

/-- An expression that names no temporary evaluates alike in stores that agree off the
temporaries. The program has no state-reading function. -/
private theorem ceval_agree {Γ₀ : UnorderedProgram} {f : Fac} {σ σ' : Store} (hσ : Agree σ σ')
    (hSF : Γ₀.stateFunctions = [])
    {e : Expr} (he : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, IsTemp x = false) :
    ceval Γ₀ f σ' e = ceval Γ₀ f σ e :=
  eval_agree (hSF := hSF) hσ he

/-- A witness of a constrained type names no temporary. -/
private theorem SimCtx.witness_ok (hc : SimCtx Γ) {c : ConstrainedDecl}
    (hcm : c ∈ (Cx Γ).constrained) {e : Expr} (hw : c.witness = some e) :
    ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, IsTemp x = false := fun x hx =>
  hc.witness _ (List.mem_flatMap.2 ⟨c, hcm, by
    simpa only [hw, Option.map_some, Option.getD_some] using List.mem_map.2 ⟨x, hx, rfl⟩⟩)

/-- The field writes of an allocation whose initializers name no temporary are the same in a
store that agrees off the temporaries. -/
private theorem SimCtx.newWrites_agree (hc : SimCtx Γ) {f : Fac} {σ σ' : Store}
    (hσ : Agree σ σ') {h o : SemValue} {inits : List (FieldRef × Expr)}
    (hfv : ∀ e ∈ inits.map Prod.snd, ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e,
      IsTemp x = false) :
    ∀ {fs : List (FieldRef × FieldDecl)} {h₁ h' : SemValue},
      NewWrites (Cx Γ) f σ h o inits fs h₁ h' → NewWrites (Cx Γ) f σ' h o inits fs h₁ h'
  | [], _, _, hw => hw
  | (r, d) :: fs, _, _, ⟨e, w, h₂, hfd, hie, hev, hs, hty, hwr, hrest⟩ => by
    exact ⟨e, w, h₂, hfd, hie, (ceval_agree (hSF := hc.noState) hσ (hfv _ (lookup_mem hie))).trans
        hev, hs, hty, hwr,
      hc.newWrites_agree hσ hfv hrest⟩

/-- Stores that agree off the temporaries, with `$heap` bound to the same heap where they do not
bind it, agree off the temporaries. -/
private theorem agree_heapStore {σ σ' : Store} (h : Agree σ σ') (hp : SemValue) :
    Agree (heapStore σ hp) (heapStore σ' hp) := fun y hy => by simp only [heapStore, h y hy]

/-- The events of an element access of an array and at an index that name no temporary are
related in states that agree off the temporaries. The program has no state-reading function. -/
private theorem boundsEvents_rel {tt : Core.Expression.Ident → Option LMonoTy} {s s' : CState}
    (hSF : (Cx Γ).stateFunctions = [])
    (hrel : StRel tt s s') {a i : Expr}
    (ha : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) a, IsTemp x = false)
    (hi : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) i, IsTemp x = false) (f : Fac)
    (md : MD) :
    EvRel (boundsEvents (Cx Γ) f s.env.store s.heap a i md)
      (boundsEvents (Cx' Γ) f s'.env.store s'.heap a i md) := by
  rw [SimCtx.boundsEvents_eq, hrel.heap]
  refine .cons ⟨rfl, rfl, trivial, rfl, rfl,
    eval_agree (hSF := hSF) (agree_heapStore hrel.agree _) fun x hx => ?_⟩ .nil
  rcases CopyAssignedInputs.inBoundsT_fv hx with hn | hn
  · exact ha x hn
  · exact hi x hn

/-- The events of checks that name no temporary are related in stores that agree off the
temporaries. The program has no state-reading function. -/
private theorem checkEvents_agree {cs : List (Cmd CortexExpression)}
    (hSF : (Cx Γ).stateFunctions = [])
    (hok : ∀ c ∈ cs, COK (.cmd c)) (f : Fac) {ρ ρ' : Store} (hρ : Agree ρ ρ') :
    EvRel (checkEvents (Cx Γ) cs f ρ) (checkEvents (Cx' Γ) cs f ρ') := by
  rw [SimCtx.checkEvents_eq]
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    refine EvRel.append ?_ (ih fun c hc => hok c (.tail _ hc))
    have he := fun e he => eval_agree (hSF := hSF) (Γ := Cx Γ) (f := f) hρ ((hok c (.head _)).1 e
        he)
    cases c
    case set l _ _ =>
      cases l <;> simp only [eraseCmd, Cmd.emittedEvents] <;>
        first | exact .nil | exact .cons ⟨rfl, rfl, trivial, rfl, rfl,
          LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun _ _ h => by simp at h⟩ .nil
    all_goals simp only [eraseCmd, Cmd.emittedEvents] <;>
      first
        | exact .nil
        | exact .cons ⟨rfl, rfl, trivial, rfl, rfl, he _ (.head _)⟩ .nil
        | exact .cons ⟨rfl, rfl, trivial, rfl, rfl, he _ (.head _)⟩
            (.cons ⟨rfl, rfl, trivial, rfl, rfl, he _ (.head _)⟩ .nil)

/-- An allocation of the input is simulated (`CmdGoal`). -/
theorem cmdGoal_new (hc : SimCtx Γ) {s : CState} {x : Core.Expression.Ident} {ty : TypeName}
    {inits : List (FieldRef × Expr)} {md : MD} {cd : CompositeDecl} {v h₁ h' : SemValue}
    {σ' : Store}
    (hcd : (Cx Γ).findComposite? ty = some cd) (hn : NewObj s.env.factory s.heap ty v h₁)
    (hw : NewWrites (Cx Γ) s.env.factory s.env.store s.heap v inits (listedFields (Cx Γ) ty inits)
      h₁ h')
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x v)
    (hu : UpdateState Core.Expression s.env.store x v σ')
    (hov : ObjConstrained (Cx Γ) s.env.factory h' v) :
    CmdGoal Γ s (.new x ty inits md) { s with env := { s.env with store := σ' }, heap := h' }
      [] := by
  intro tt s' ann htt hok _ _ _ _ _ _ hrel
  obtain ⟨σ₁', hst', hu', hrel'⟩ := write_sim htt hrel (hok.2.1 x (.head _)) hst hu
  have hw' := hc.newWrites_agree hrel.agree (fun e he => hok.1 e he) hw
  rw [← hrel.factory, ← hrel.heap] at hn hw'
  rw [← SimCtx.newWrites_eq, ← SimCtx.listedFields_eq] at hw'
  rw [← hrel.factory, ← SimCtx.objConstrained_eq] at hov
  exact ⟨_, [], .new hcd hn hw' hst' hu' hov, .nil, hrel'.withHeap h'⟩

/-- A type test of the input is simulated (`CmdGoal`). The program has no state-reading function. -/
theorem cmdGoal_instanceOf {s : CState} {x : Core.Expression.Ident} {obj : Expr} {ty : LTy}
    (hSF : (Cx Γ).stateFunctions = [])
    {md : MD} {v : SemValue} {mty : LMonoTy} {b : Bool} {σ' : Store}
    (hm : LTy.toMonoType? ty = some mty)
    (hv : ceval (Cx Γ) s.env.factory s.env.store obj = some v)
    (htt : TypeTest (Cx Γ) s.env.factory v mty b)
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b))
    (hu : UpdateState Core.Expression s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b) σ') :
    CmdGoal Γ s (.instanceOf x obj ty md) { s with env := { s.env with store := σ' } } [] := by
  intro tt s' ann htt' hok _ _ _ _ _ _ hrel
  obtain ⟨σ₁', hst', hu', hrel'⟩ := write_sim htt' hrel (hok.2.1 x (.head _)) hst hu
  have hv' := (ceval_rel (hSF := hSF) hrel (hok.1 obj (.head _))).trans hv
  rw [← hrel.factory, ← SimCtx.typeTest_eq] at htt
  rw [← hrel.factory] at hst' hu'
  exact ⟨_, [], .instanceOf hm hv' htt hst' hu', .nil, hrel'⟩

/-- An array allocation of the input is simulated (`CmdGoal`). The program has no state-reading
function. -/
theorem cmdGoal_newArray {s : CState} {x : Core.Expression.Ident} {ety : LTy}
    (hSF : (Cx Γ).stateFunctions = [])
    {len : Expr} {md : MD} {t : LMonoTy} {n v h' : SemValue} {σ' : Store}
    (hm : LTy.toMonoType? ety = some t)
    (hat : arrayTy t ∈ arrayTys (Cx Γ)) (hin : ElemInhabited (Cx Γ) s.env.factory t)
    (hl : ceval (Cx Γ) s.env.factory s.env.store len = some n) (hn : IsOfTy s.env.factory n .int)
    (hna : NewArr (Cx Γ) s.env.factory s.heap t n v h')
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x v)
    (hu : UpdateState Core.Expression s.env.store x v σ') :
    CmdGoal Γ s (.newArray x ety len md) { s with env := { s.env with store := σ' }, heap := h' }
      (negLenEvents (Cx Γ) s.env.factory n md) := by
  intro tt s' ann htt hok _ _ _ _ _ _ hrel
  obtain ⟨σ₁', hst', hu', hrel'⟩ := write_sim htt hrel (hok.2.1 x (.head _)) hst hu
  have hl' := (ceval_rel (hSF := hSF) hrel (hok.1 len (.head _))).trans hl
  have hna' : NewArr (Cx' Γ) s.env.factory s.heap t n v h' := by
    simp only [NewArr, SimCtx.heapClosed_eq] at hna ⊢; exact hna
  rw [← hrel.factory, ← hrel.heap] at hna'
  rw [← hrel.factory, ← SimCtx.elemInhabited_eq] at hin
  rw [← hrel.factory] at hn
  refine ⟨_, _, .newArray hm (SimCtx.arrayTys_mem hat) hin hl' hn hna' hst' hu', ?_,
    hrel'.withHeap h'⟩
  rw [SimCtx.negLenEvents_eq, hrel.factory]
  exact EvRel.refl _

/-- An element read of the input is simulated (`CmdGoal`). The program has no state-reading
function. -/
theorem cmdGoal_readElem {s : CState} {x : Core.Expression.Ident} {arr idx : Expr} {ety : LTy}
    (hSF : (Cx Γ).stateFunctions = [])
    {md : MD} {a i : SemValue} {t : LMonoTy} {w : SemValue} {σ' : Store}
    (ha : ceval (Cx Γ) s.env.factory s.env.store arr = some a)
    (hal : apiHolds s.env.factory [("$h", s.heap), ("$o", a)]
      (allocatedT (apiVar "$h") (apiVar "$o")))
    (hi : ceval (Cx Γ) s.env.factory s.env.store idx = some i) (hit : IsOfTy s.env.factory i .int)
    (hm : LTy.toMonoType? ety = some t) (hat : arrayTy t ∈ arrayTys (Cx Γ))
    (hrd : apiEval s.env.factory [("$h", s.heap), ("$o", a), ("$i", i)]
      (elemReadT (eraseMono (Cx Γ) t)) = some w)
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x w)
    (hu : UpdateState Core.Expression s.env.store x w σ') :
    CmdGoal Γ s (.readElem x arr idx ety md) { s with env := { s.env with store := σ' } }
      (boundsEvents (Cx Γ) s.env.factory s.env.store s.heap arr idx md) := by
  intro tt s' ann htt hok _ _ _ _ _ _ hrel
  obtain ⟨σ₁', hst', hu', hrel'⟩ := write_sim htt hrel (hok.2.1 x (.head _)) hst hu
  have ha' := (ceval_rel (hSF := hSF) hrel (hok.1 arr (.head _))).trans ha
  have hi' := (ceval_rel (hSF := hSF) hrel (hok.1 idx (.tail _ (.head _)))).trans hi
  rw [← hrel.factory, ← hrel.heap] at hal hrd
  rw [← hrel.factory] at hit
  rw [← SimCtx.eraseMono_eq] at hrd
  refine ⟨_, _, .readElem ha' hal hi' hit hm (SimCtx.arrayTys_mem hat) hrd hst' hu', ?_,
    hrel'⟩
  rw [hrel.factory]
  exact boundsEvents_rel (hSF := hSF) hrel (hok.1 arr (.head _)) (hok.1 idx (.tail _ (.head _))) _
      md

/-- An element write of the input is simulated (`CmdGoal`). -/
theorem cmdGoal_writeElem (hc : SimCtx Γ) {s : CState} {arr idx rhs : Expr} {ety : LTy} {md : MD}
    {a i w : SemValue} {t : LMonoTy} {h' : SemValue}
    (ha : ceval (Cx Γ) s.env.factory s.env.store arr = some a)
    (hal : apiHolds s.env.factory [("$h", s.heap), ("$o", a)]
      (allocatedT (apiVar "$h") (apiVar "$o")))
    (hi : ceval (Cx Γ) s.env.factory s.env.store idx = some i) (hit : IsOfTy s.env.factory i .int)
    (hw : ceval (Cx Γ) s.env.factory s.env.store rhs = some w)
    (hsafe : SafeRef s.env.factory s.heap w)
    (hm : LTy.toMonoType? ety = some t) (hat : arrayTy t ∈ arrayTys (Cx Γ))
    (hwt : IsOfTy s.env.factory w (eraseMono (Cx Γ) t))
    (hwr : apiEval s.env.factory [("$h", s.heap), ("$o", a), ("$i", i), ("$w", w)]
      (elemWriteT (eraseMono (Cx Γ) t)) = some h') :
    CmdGoal Γ s (.writeElem arr idx rhs ety md) { s with heap := h' }
      (boundsEvents (Cx Γ) s.env.factory s.env.store s.heap arr idx md ++
        checkEvents (Cx Γ) (checkOf (Cx Γ) true (mangle t) rhs md)
          s.env.factory (heapStore s.env.store s.heap)) := by
  intro tt s' ann htt hok _ _ _ _ _ _ hrel
  have ha' := (ceval_rel (hSF := hc.noState) hrel (hok.1 arr (.head _))).trans ha
  have hi' := (ceval_rel (hSF := hc.noState) hrel (hok.1 idx (.tail _ (.head _)))).trans hi
  have hw' := (ceval_rel (hSF := hc.noState) hrel (hok.1 rhs (.tail _ (.tail _ (.head _))))).trans
      hw
  rw [← hrel.factory, ← hrel.heap] at hal hwr hsafe
  rw [← hrel.factory] at hit hwt
  rw [← SimCtx.eraseMono_eq] at hwr hwt
  refine ⟨_, _, .writeElem ha' hal hi' hit hw' hsafe hm (SimCtx.arrayTys_mem hat) hwt hwr, ?_,
    hrel.withHeap h'⟩
  rw [SimCtx.checkOf_eq, hrel.factory]
  refine (boundsEvents_rel (hSF := hc.noState) (Γ := Γ) hrel (hok.1 arr (.head _))
    (hok.1 idx (.tail _ (.head _))) _ md).append (checkEvents_agree (hSF := hc.noState) (Γ := Γ)
      (hc.checkOf_ok (hok.1 rhs (.tail _ (.tail _ (.head _))))
        (hok.2.2.2.2.1 rhs (.tail _ (.tail _ (.head _))))
        (hok.pure rhs (.tail _ (.tail _ (.head _))))) _ ?_)
  rw [hrel.heap]
  exact agree_heapStore hrel.agree _

/-- An array length read of the input is simulated (`CmdGoal`). The program has no state-reading
function. -/
theorem cmdGoal_arrayLength {s : CState} {x : Core.Expression.Ident} {arr : Expr} {md : MD}
    (hSF : (Cx Γ).stateFunctions = [])
    {a n : SemValue} {σ' : Store}
    (ha : ceval (Cx Γ) s.env.factory s.env.store arr = some a)
    (hal : apiHolds s.env.factory [("$h", s.heap), ("$o", a)]
      (allocatedT (apiVar "$h") (apiVar "$o")))
    (hn : apiEval s.env.factory [("$h", s.heap), ("$o", a)] lengthReadT = some n)
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x n)
    (hu : UpdateState Core.Expression s.env.store x n σ') :
    CmdGoal Γ s (.arrayLength x arr md) { s with env := { s.env with store := σ' } } [] := by
  intro tt s' ann htt hok _ _ _ _ _ _ hrel
  obtain ⟨σ₁', hst', hu', hrel'⟩ := write_sim htt hrel (hok.2.1 x (.head _)) hst hu
  have ha' := (ceval_rel (hSF := hSF) hrel (hok.1 arr (.head _))).trans ha
  rw [← hrel.factory, ← hrel.heap] at hal hn
  exact ⟨_, [], .arrayLength ha' hal hn hst' hu', .nil, hrel'⟩

/-- A component test of the input is simulated (`CmdGoal`). The program has no state-reading
function. -/
theorem cmdGoal_instanceOfComponent {s : CState} {x : Core.Expression.Ident} {obj arr : Expr}
    (hSF : (Cx Γ).stateFunctions = [])
    {md : MD} {v a : SemValue} {b : Bool} {σ' : Store}
    (hv : ceval (Cx Γ) s.env.factory s.env.store obj = some v)
    (ha : ceval (Cx Γ) s.env.factory s.env.store arr = some a)
    (hct : ComponentTest (Cx Γ) s.env.factory v a b)
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b))
    (hu : UpdateState Core.Expression s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b) σ') :
    CmdGoal Γ s (.instanceOfComponent x obj arr md) { s with env := { s.env with store := σ' } }
      [] := by
  intro tt s' ann htt hok _ _ _ _ _ _ hrel
  obtain ⟨σ₁', hst', hu', hrel'⟩ := write_sim htt hrel (hok.2.1 x (.head _)) hst hu
  have hv' := (ceval_rel (hSF := hSF) hrel (hok.1 obj (.head _))).trans hv
  have ha' := (ceval_rel (hSF := hSF) hrel (hok.1 arr (.tail _ (.head _)))).trans ha
  rw [← hrel.factory, ← SimCtx.componentTest_eq] at hct
  rw [← hrel.factory] at hst' hu'
  exact ⟨_, [], .instanceOfComponent hv' ha' hct hst' hu', .nil, hrel'⟩

/-- A throw of the input is simulated (`CmdGoal`). The program has no state-reading function. -/
theorem cmdGoal_throw {s : CState} {e : Expr} {md : MD} {v : SemValue}
    (hSF : (Cx Γ).stateFunctions = [])
    (hv : ceval (Cx Γ) s.env.factory s.env.store e = some v)
    (hsafe : SafeRef s.env.factory s.heap v) :
    CmdGoal Γ s (.throw e md) { s with exn := some v } [] := by
  intro tt s' ann htt hok _ _ _ _ _ _ hrel
  have hv' := (ceval_rel (hSF := hSF) hrel (hok.1 e (.head _))).trans hv
  rw [← hrel.factory, ← hrel.heap] at hsafe
  exact ⟨_, [], .throw hv' hsafe, .nil, hrel.withExn (some v)⟩

/-- A snapshot of the input is simulated by itself (`CmdGoal`): related states stay related
whatever their stamps. -/
theorem cmdGoal_snapshot {s : CState} {l : String} {md : MD} :
    CmdGoal Γ s (.snapshot l md) { s with times := s.times.record l s.env.store s.heap } [] :=
  fun _ _ _ _ _ _ _ _ _ _ _ hrel =>
    ⟨_, [], .snapshot, .nil, ⟨hrel.factory, hrel.heap, hrel.agree, hrel.free, hrel.temps, hrel.exn,
      hrel.times.record l ⟨hrel.heap, hrel.agree⟩⟩⟩

/-- A virtual call of the input is simulated (`CmdGoal`), when its call is (`CallGoal`). -/
theorem cmdGoal_vcall (hc : SimCtx Γ) {s s₁ : CState} {lhs : List Core.Expression.Ident}
    {owner meth : String} {r : Expr} {rs : List Expr} {md : MD} {v : SemValue} {t : LMonoTy}
    {evs : Trace Core.Expression}
    (hv : ceval (Cx Γ) s.env.factory s.env.store r = some v)
    (hdt : semDynTy (Cx Γ) s.env.factory v = some t)
    (ih : CallGoal Γ s lhs ((Cx Γ).dispatch owner meth t) (r :: rs) md s₁ evs) :
    CmdGoal Γ s (.virtualCall lhs owner meth (r :: rs) md) s₁
      (stateCheckEvents (Cx Γ) (callPreChecks (Cx Γ) (implName owner meth) (r :: rs) md) s ++
        evs) := by
  intro tt s' ann htt hok hty hts hwf hsv hm hsf hst
  have hv' := (ceval_rel (hSF := hc.noState) hst (hok.1 r (.head _))).trans hv
  obtain ⟨s₁', evs', hcall, hrel, hst'⟩ := ih tt s' ann htt (fun x hx => hok.2.1 x hx)
    (fun e he => hok.1 e he) (hty.2.1 _ (HeapExplicit.dispatch_mem _ _ _ _)) hts hwf hsv hm hsf
    hst
  rw [← hst.factory] at hdt
  rw [← SimCtx.dispatch_eq] at hcall
  refine ⟨s₁', _, .virtualCall hv' hdt hcall, ?_, hst'⟩
  have hpre : callPreChecks (Cx' Γ) (implName owner meth) (r :: rs) md = [] :=
    List.flatMap_eq_nil_iff.2 fun ⟨t?, a⟩ hm => by
      rw [SimCtx.procConstrained_eq] at hm
      rw [(hc.procConstrained_none _).1 t? (List.of_mem_zip hm).1]
  rw [hc.callPreChecks_nil, hpre]
  exact hrel

end Cmds

/-! ## Calls -/

section Calls

variable {Γ : UnorderedProgram}

/-- Reading names that are no temporaries in a store that agrees off the temporaries reads the
same values. -/
theorem readValues_agree {f : Fac} {σ σ' : Store} (hσ : Agree σ σ') :
    ∀ {ys : List Core.Expression.Ident} {vs : List SemValue}, ReadValues f σ ys vs →
      (∀ y ∈ ys, IsTemp y = false) → ReadValues f σ' ys vs
  | _, _, .read_none, _ => .read_none
  | _, _, .read_some hx hv hr, hy =>
    .read_some ((hσ _ (hy _ (.head _))).trans hx) hv
      (readValues_agree hσ hr fun y h => hy y (.tail _ h))

/-- Values of the types of the values names that are no temporaries hold have the types of the
values held in a store that agrees off the temporaries. -/
theorem storedTys_agree {f : Fac} {σ σ' : Store} (hσ : Agree σ σ') :
    ∀ {ys : List Core.Expression.Ident} {vs : List SemValue},
      List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) f σ) ys vs →
      (∀ y ∈ ys, IsTemp y = false) →
      List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) f σ') ys vs
  | _, _, .nil, _ => .nil
  | _, _, .cons h₁ hr, hy =>
    .cons (storedTy_at h₁ (hσ _ (hy _ (.head _))))
        (storedTys_agree hσ hr fun y h => hy y (.tail _ h))

/-- Updating names that are no temporaries keeps stores agreeing off the temporaries, and keeps
the other names of the second store. -/
theorem updateStates_agree :
    ∀ {σ σ' σL : Store} {ys : List Core.Expression.Ident} {vs : List SemValue},
      Agree σ σ' → UpdateStates σ ys vs σL → (∀ y ∈ ys, IsTemp y = false) →
      ∃ σL', UpdateStates σ' ys vs σL' ∧ Agree σL σL' ∧ ∀ y, y ∉ ys → σL' y = σ' y
  | _, _, _, _, _, hσ, .update_none, _ => ⟨_, .update_none, hσ, fun _ _ => rfl⟩
  | σ, σ', _, x :: ys, v :: vs, hσ, .update_some hu hus, hy => by
    obtain ⟨hs, rfl⟩ := updateState_eq hu
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
    have hx := hy _ (.head _)
    have hσ₁ : Agree (σ.update x v) (σ'.update x v) := fun z hz => by
      by_cases hzx : z = x
      · subst hzx; simp [SemanticStore.update]
      · simp only [SemanticStore.update, hzx, ↓reduceIte]; exact hσ z hz
    obtain ⟨σL', hus', hL, hk⟩ := updateStates_agree hσ₁ hus fun y h => hy y (.tail _ h)
    refine ⟨σL', .update_some (updateState_update _ ((hσ x hx).trans hw)) hus', hL,
      fun y hyn => ?_⟩
    have hyx : y ≠ x := fun he => hyn (he ▸ .head _)
    rw [hk y fun hm => hyn (.tail _ hm)]
    simp [SemanticStore.update, hyx]

/-- Expressions that name no temporary evaluate in a store that agrees off the temporaries as
they do. The program has no state-reading function. -/
theorem evalExpressions_agree {Γ₀ : UnorderedProgram} {f : Fac} {σ σ' : Store}
    (hSF : Γ₀.stateFunctions = [])
    (hσ : Agree σ σ') :
    ∀ {es : List Expr} {vs : List SemValue}, EvalExpressions f σ (es.map (eraseExpr Γ₀)) vs →
      (∀ e ∈ es, ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, IsTemp x = false) →
      EvalExpressions f σ' (es.map (eraseExpr Γ₀)) vs
  | [], _, h, _ => by cases h; exact .eval_none
  | e :: es, _, h, he => by
    cases h with
    | eval_some _ hv hr =>
      have hv' := (eval_agree (hSF := hSF) (Γ := Γ₀) (f := f) hσ (he e (.head _))).trans hv
      refine .eval_some (fun x hx => ?_) hv'
          (evalExpressions_agree (hSF := hSF) hσ hr fun e h => he e (.tail _ h))
      obtain ⟨u, hu, -⟩ := LExpr.denoteEval_defines hv' x hx
      simp [hu]

/-- A target of the outputs that are not inputs is a target. -/
theorem mem_outOnlyLhs {p : Procedure} {lhs : List Core.Expression.Ident}
    {y : Core.Expression.Ident}
    (h : y ∈ outOnlyLhs p lhs) : y ∈ lhs := by
  simp only [outOnlyLhs, List.mem_map, List.mem_filter] at h
  obtain ⟨⟨y', o⟩, ⟨hm, -⟩, rfl⟩ := h
  exact (List.of_mem_zip hm).1

/-- A call frame from a store, entered from a store that agrees off the temporaries with
arguments and targets that name none, is the same frame, in a context without globals, for a
callee with the same parameters. -/
theorem callFrame_agree (hc : SimCtx Γ) {f : Fac} {σ σ' σ₀ : Store} (hσ : Agree σ σ')
    {p p' : Procedure} {args : List Expr} {lhs : List Core.Expression.Ident}
    (h : CallFrame (Cx Γ) f σ p args lhs σ₀) (hin : p'.inputs = p.inputs)
    (hout : p'.outputs = p.outputs) (hl : ∀ x ∈ lhs, IsTemp x = false)
    (ha : ∀ e ∈ args, ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, IsTemp x = false) :
    CallFrame (Cx' Γ) f σ' p' args lhs σ₀ := by
  obtain ⟨gvals, ins, outs, σG, σI, hrg, hig, hev, hii, hro, hio⟩ := h
  rw [hc.callGlobals_nil] at hrg hig
  cases hrg
  cases hig
  have hch : chosenOutputs p' = chosenOutputs p := by simp only [chosenOutputs, hin, hout]
  have hoo : outOnlyLhs p' = outOnlyLhs p := by funext l; simp only [outOnlyLhs, hin, hout]
  refine ⟨[], ins, outs, _, σI, by rw [hc.callGlobals_nil']; exact .read_none,
    by rw [hc.callGlobals_nil']; exact .init_none, ?_, by rw [hin]; exact hii, ?_,
    by rw [hch]; exact hio⟩
  · rw [SimCtx.eraseExpr_eq]
    exact evalExpressions_agree (hSF := hc.noState) hσ hev ha
  · rw [hoo]
    exact readValues_agree hσ hro fun y hy => hl y (mem_outOnlyLhs hy)

/-- A procedure of the input names no temporary among its parameters. -/
theorem SimCtx.param_ok (hc : SimCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures)
    {xt : Core.Expression.Ident × LTy} (hxt : xt ∈ p.inputs ++ p.outputs) : IsTemp xt.1 = false :=
  hc.names _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by
    simp only [HeapExplicit.procVarNames]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hxt))⟩))

/-- The entry store of a call of the input binds no temporary. -/
theorem callFrame_free (hc : SimCtx Γ) {f : Fac} {σ σ₀ : Store} {n : ProcName} {p : Procedure}
    {args : List Expr} {lhs : List Core.Expression.Ident}
    (hfp : (Cx Γ).findProcedure? n = some p) (hcf : CallFrame (Cx Γ) f σ p args lhs σ₀) :
    ∀ y : Core.Expression.Ident, IsTemp y = true → σ₀ y = none := by
  have hp : p ∈ Γ.procedures := List.mem_of_find?_eq_some hfp
  obtain ⟨-, -, -, ins, outs, -, -, hval⟩ := HeapExplicit.callFrame_facts (Γ := Cx Γ) hcf
  intro y hy
  refine Option.eq_none_iff_forall_ne_some.2 fun v hv => ?_
  rcases hval y v hv with ⟨hg, -⟩ | ⟨xt, hxt, rfl⟩ | ⟨xt, hxt, rfl⟩
  · rw [show (Program.unordered (Cx Γ)).ctx = Cx Γ from rfl, hc.callGlobals_nil] at hg; cases hg
  · rw [hc.param_ok hp (List.mem_append_left _ (List.of_mem_zip hxt).1)] at hy; cases hy
  · have hxo : xt ∈ p.outputs := (List.mem_filter.1 (List.of_mem_zip hxt).1).1
    rw [hc.param_ok hp (List.mem_append_right _ hxo)] at hy; cases hy

/-- No global, in a context without globals, is a typed global. -/
theorem SimCtx.globalsAnn (hc : SimCtx Γ) (ann : Core.Expression.Ident → Option LMonoTy) :
    HeapExplicit.GlobalsAnn (Cx Γ) ann := fun g hg => by
  rw [show (Cx Γ).globals = [] from hc.glob] at hg; cases hg

/-- The callee's state after a call that copies back no global is the caller's. -/
theorem SimCtx.globalsBack_eq (hc : SimCtx Γ) {f : Fac} {p : Procedure} {σ σE σG : Store}
    (h : GlobalsBack (Cx Γ) f p σ σE σG) : σG = σ := by
  obtain ⟨gv, hr, hu⟩ := h
  rw [hc.callGlobals_nil] at hr hu
  cases hr; cases hu; rfl

/-- A call copies back no global in the output's context. -/
theorem SimCtx.globalsBack' (hc : SimCtx Γ) (f : Fac) (p : Procedure) (σ σE : Store) :
    GlobalsBack (Cx' Γ) f p σ σE σ :=
  ⟨[], by rw [hc.callGlobals_nil']; exact .read_none,
      by rw [hc.callGlobals_nil']; exact .update_none⟩

/-- The output's precondition events of a call of a lowered procedure are the input's. -/
theorem requiresEvents_eq (p : Procedure) (md : MD) (f : Fac) (σ₀ : Store) :
    requiresEvents (Cx' Γ) (lowerProc Γ p) md f σ₀ = requiresEvents (Cx Γ) p md f σ₀ := by
  rw [cx'_eq, requiresEvents_procs]; rfl

/-- Parameters and `init`s without a constrained type give no constrained variable. -/
theorem constrainedVars_eq_nil {Γ₀ : UnorderedProgram} {ps : List (Core.Expression.Ident × LTy)}
    {b : Option Body} (hps : ∀ xt ∈ ps, constrainedName? Γ₀ xt.2 = none)
    (hb : ∀ b₀, b = some b₀ → ∀ lb ∈ b₀.cfg.blocks, ∀ x t e md,
      IRCmd.cmd (.init x t e md) ∈ lb.2.cmds → constrainedName? Γ₀ t = none) :
    constrainedVars Γ₀ ps b = [] := by
  have hp : ∀ (l : List (Core.Expression.Ident × LTy)) (m : List (String × String)),
      (∀ xt ∈ l, constrainedName? Γ₀ xt.2 = none) →
      l.foldl (fun m (x, t) => addConstrainedVar Γ₀ m x t) m = m := by
    intro l
    induction l with
    | nil => intro m _; rfl
    | cons xt l ih =>
      intro m h
      simp only [List.foldl_cons]
      rw [show addConstrainedVar Γ₀ m xt.1 xt.2 = m by
        simp only [addConstrainedVar, h xt (.head _)]]
      exact ih m fun y hy => h y (.tail _ hy)
  have hnone : constrainedVars Γ₀ ps none = [] := hp ps [] hps
  cases b with
  | none => exact hnone
  | some b₀ =>
    rw [PruneUnreachable.constrainedVars_eq, hnone, List.append_nil, List.reverse_eq_nil_iff]
    refine List.filterMap_eq_nil_iff.2 fun a ha => ?_
    simp only [Body.inits, List.mem_flatMap, List.mem_filterMap] at ha
    obtain ⟨lb, hlb, c, hc, hca⟩ := ha
    rcases c with ⟨x, t, e, md⟩ | _ <;> simp only [Option.some.injEq, reduceCtorEq] at hca
    subst hca
    simp [hb b₀ rfl lb hlb x t e md hc]

/-- A `init` of lowered commands is one of the commands. -/
theorem init_of_lowerCmds {u : List String} {cs : List IRCmd} {x : Core.Expression.Ident}
    {t : LTy} {e : ExprOrNondet CortexExpression} {md : MD}
    (h : IRCmd.cmd (.init x t e md) ∈ (lowerCmds Γ u cs).2.1) :
        IRCmd.cmd (.init x t e md) ∈ cs := by
  rcases mem_lowerCmds Γ u cs _ h with h | ⟨_, _, _, _, _, _, -, -, h⟩
  · exact h
  · exact absurd rfl (groupCmds_noInit h x t e md)

/-- The type of the temporary of a call is the type of an input of a procedure. -/
theorem tempDecl_ty {cs : List IRCmd} {c : IRCmd} (h : TempDecl Γ cs c) :
    ∃ lhs q args md p, .call lhs q args md ∈ cs ∧ Γ.findProcedure? q = some p ∧ ∃ k b n ty t,
      (k, b, ty) ∈ snapPositions p lhs args ∧ p.inputs[k]? = some (n, ty) ∧
      c = .cmd (.init (ident t) ty .nondet .empty) := by
  obtain ⟨lhs, q, args, md, p, u₀, hm, hp, ⟨⟨k, b, ty⟩, t⟩, hst, rfl⟩ := h
  have hs := (List.of_mem_zip hst).1
  obtain ⟨-, ⟨n, hn⟩, -⟩ := mem_snapPositions hs
  exact ⟨lhs, q, args, md, p, hm, hp, k, b, n, ty, t, hs, hn, rfl⟩

/-- A declaration of a temporary has a type that is not constrained. -/
theorem SimCtx.tempDecl_unconstrained (hc : SimCtx Γ) {cs : List IRCmd} {x : Core.Expression.Ident}
    {t : LTy} {e : ExprOrNondet CortexExpression} {md : MD}
    (h : TempDecl Γ cs (.cmd (.init x t e md))) : constrainedName? (Cx Γ) t = none := by
  obtain ⟨_, _, _, _, p, _, hp, _, _, n, ty, _, _, hn, he⟩ := tempDecl_ty h
  have ht : t = ty := by cases he; rfl
  subst ht
  exact hc.params p (List.mem_of_find?_eq_some hp) (n, t)
    (List.mem_append_left _ (List.mem_of_getElem? hn))

/-- The `init`s of a lowered body of the input have no constrained type. -/
theorem SimCtx.lowered_inits (hc : SimCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures) {b : Body}
    (hb : p.body = some b) :
    ∀ lb ∈ (lowerBody Γ b).cfg.blocks, ∀ x t e md,
      IRCmd.cmd (.init x t e md) ∈ lb.2.cmds → constrainedName? (Cx Γ) t = none := by
  intro lb hlb x t e md hm
  have hD : IRCmd.cmd (.init x t e md) ∈ (lowerBlocks Γ [] b.cfg.blocks).1 →
      constrainedName? (Cx Γ) t = none := fun hd => by
    obtain ⟨_, _, h⟩ := (lowerBlocks_names Γ [] b.cfg.blocks).2.2 _ hd
    exact hc.tempDecl_unconstrained h
  have hL : ∀ lb' ∈ (lowerBlocks Γ [] b.cfg.blocks).2,
      IRCmd.cmd (.init x t e md) ∈ lb'.2.cmds → constrainedName? (Cx Γ) t = none := by
    intro lb' hlb' hm'
    obtain ⟨lb₀, hlb₀, u₀, rfl, -⟩ := mem_lowerBlocks Γ [] b.cfg.blocks lb' hlb'
    exact hc.inits p hp b hb lb₀ hlb₀ x t e md (init_of_lowerCmds hm')
  rcases mem_lowerBody hlb with h | h | ⟨blk, hblk, h⟩
  · exact hL lb h hm
  · rw [h] at hm; exact hD hm
  · rw [h] at hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hD hm
    · exact hL _ hblk hm


/-- A procedure of the input, and its lowering, have no constrained variable. -/
theorem SimCtx.constrainedVars_nil (hc : SimCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures) :
    constrainedVars (Cx Γ) (p.inputs ++ p.outputs) p.body = [] ∧
      constrainedVars (Cx' Γ) ((lowerProc Γ p).inputs ++ (lowerProc Γ p).outputs)
        (lowerProc Γ p).body = [] := by
  refine ⟨constrainedVars_eq_nil (hc.params p hp) fun b hb => hc.inits p hp b hb,
    constrainedVars_eq_nil (Γ₀ := Cx' Γ) (hc.params p hp) fun b' hb' => ?_⟩
  simp only [lowerProc] at hb'
  cases hb : p.body with
  | none => rw [hb] at hb'; cases hb'
  | some b =>
    rw [hb] at hb'
    cases hb'
    exact hc.lowered_inits hp hb

/-- The checks of the entry and of a normal return of a procedure, read in a frame without
constrained variables, are none. -/
private theorem checks_nil {Γ₀ : UnorderedProgram} {p : Procedure}
    (h : constrainedVars Γ₀ (p.inputs ++ p.outputs) p.body = []) :
    entryChecks Γ₀ p = [] ∧ exitChecks Γ₀ p = [] ∧ procVars Γ₀ p = [] := by
  refine ⟨List.flatMap_eq_nil_iff.2 fun xt _ => ?_, List.flatMap_eq_nil_iff.2 fun xt _ => ?_, ?_⟩
  · simp only [h, checkVar, List.lookup]
  · simp only [h, checkVar, List.lookup, List.map_nil]
  · simp only [procVars, h, List.filter_nil]

/-- A procedure of the input checks nothing at its entry and its normal return, and has no
constrained variable; so does its lowering. -/
theorem SimCtx.checks (hc : SimCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures) :
    (entryChecks (Cx Γ) p = [] ∧ exitChecks (Cx Γ) p = [] ∧ procVars (Cx Γ) p = []) ∧
    (entryChecks (Cx' Γ) (lowerProc Γ p) = [] ∧ exitChecks (Cx' Γ) (lowerProc Γ p) = [] ∧
      procVars (Cx' Γ) (lowerProc Γ p) = []) :=
  ⟨checks_nil (hc.constrainedVars_nil hp).1, checks_nil (hc.constrainedVars_nil hp).2⟩

/-- After an update of names that are no temporaries of related stores, the states are related. -/
private theorem stRel_updates {tt : Core.Expression.Ident → Option LMonoTy} (htt : TtOK tt)
    {s s' : CState} (hst : StRel tt s s') {lhs : List Core.Expression.Ident}
    (hl : ∀ x ∈ lhs, IsTemp x = false) {outs : List SemValue} {σ' σL' : Store}
    (hup : UpdateStates s.env.store lhs outs σ') (hL : Agree σ' σL')
    (hk : ∀ y, y ∉ lhs → σL' y = s'.env.store y) {h h' : SemValue} (hh : h' = h) :
    StRel tt { s with env := { s.env with store := σ' }, heap := h }
      { s' with env := { s'.env with store := σL' }, heap := h' } := by
  have hnl : ∀ y, IsTemp y = true → y ∉ lhs := fun y hy hm => by rw [hl y hm] at hy; cases hy
  refine ⟨hst.factory, hh, hL, fun y hy => ?_, fun y m hm => ?_, hst.exn, hst.times⟩
  · show σ' y = none
    rw [HeapExplicit.updateStates_keep hup (hnl y hy)]; exact hst.free y hy
  · show ∃ v, σL' y = some v ∧ IsOfTy s.env.factory v m
    rw [hk y (hnl y (htt y m hm))]; exact hst.temps y m hm

/-- The postconditions of a procedure of the input name no temporary. -/
theorem SimCtx.ensures_names (hc : SimCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures) :
    ∀ post ∈ p.ensures, ∀ x ∈ HasFvars.getFvars (P := CortexExpression) post.cond,
      IsTemp x = false := fun post hpost x hx =>
  hc.names _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by
    simp only [HeapExplicit.procVarNames]
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_right _
      (List.mem_flatMap.2 ⟨post, hpost, hx⟩)))⟩))

/-- The postconditions of a procedure of the input name no name whose variable at a time stamp
is a temporary. -/
theorem SimCtx.ensures_stamps (hc : SimCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures) :
    ∀ post ∈ p.ensures, ∀ x ∈ HasFvars.getFvars (P := CortexExpression) post.cond,
      StampOk x := fun post hpost x hx =>
  hc.stampOk (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by
    simp only [HeapExplicit.procVarNames]
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_right _
      (List.mem_flatMap.2 ⟨post, hpost, hx⟩)))⟩))

/-- Postconditions without a time binder that name no temporary, and no name whose variable at a
time stamp is a temporary, read the same values in related states. The program has no
state-reading function. -/
theorem ensures_rel {tt : Core.Expression.Ident → Option LMonoTy} {ens : List Postcondition}
    (hSF : (Cx Γ).stateFunctions = [])
    {ins outs : List Core.Expression.Ident} {σ₀ : Store}
    (hposts : ∀ post ∈ ens, ∀ x ∈ HasFvars.getFvars (P := CortexExpression) post.cond,
      IsTemp x = false) (hpure : ∀ post ∈ ens, post.cond.timePure = true)
    (hstamps : ∀ post ∈ ens, ∀ x ∈ HasFvars.getFvars (P := CortexExpression) post.cond,
      StampOk x)
    {s s' : CState} (hst : StRel tt s s') :
    EvRel (ensuresEvents (Cx Γ) ens ins outs σ₀ s) (ensuresEvents (Cx' Γ) ens ins outs σ₀ s') := by
  unfold EvRel ensuresEvents postEventsAt
  rw [SimCtx.entryOld_eq, SimCtx.eraseExpr_eq, hst.factory]
  have hag : Agree (bindHeap s.env.store s.heap) (bindHeap s'.env.store s'.heap) :=
    fun y hy => by simp only [bindHeap, hst.agree y hy, hst.heap]
  induction ens with
  | nil => exact .nil
  | cons post L ih =>
    have ih' := ih (fun q hq => hposts q (.tail _ hq)) (fun q hq => hpure q (.tail _ hq))
      (fun q hq => hstamps q (.tail _ hq))
    simp only [List.filter_cons]
    split
    · refine .cons ⟨rfl, rfl, trivial, rfl, rfl, LExpr.denoteEval_congr _ fun x ty hx => ?_⟩ ih'
      have hx' : x ∈ LocExpr.hfvs post.cond .current (Cx Γ).sfReads :=
        (CopyAssignedInputs.getFvars_eraseExpr (Cx Γ) _ x).1 (by
          simp only [HasFvars.getFvars]
          rw [getVars_eq_freeVars_idents]
          exact List.mem_map.2 ⟨_, hx, rfl⟩)
      have hxs : IsTemp x = false ∧ StampOk x := by
        rcases CopyAssignedInputs.hfvs_sfReads_sub hSF (hpure post (.head _)) hx' with h | rfl
        · exact ⟨hposts post (.head _) x h, hstamps post (.head _) x h⟩
        · exact ⟨heap_notTemp, stampOk_heap⟩
      simp only [postStore, Stamps.bind_agreeOn hst.times hag hxs.1 fun z hz => hxs.2.notTemp hz]
    · exact ih'

/-- **A call of the input whose callee returns is simulated by the same call** (`CallGoal`), when
the callee's run is (`BodyGoal`). -/
theorem callGoal_normal (hc : SimCtx Γ) {s : CState} {lhs : List Core.Expression.Ident}
    {n : ProcName} {args : List Expr} {md : MD} {p : Procedure} {σ₀ : Store}
    {evs : Trace Core.Expression}
    {sE : CState} {outs : List SemValue} {σG σ' : Store}
    (hfp : (Cx Γ).findProcedure? n = some p) (habs : p.isAbstract = false)
    (hcf : CallFrame (Cx Γ) s.env.factory s.env.store p args lhs σ₀)
    (hss : StoreSafe s.env.factory s.heap σ₀)
    (hnu : n = nullableValueName → ∀ pre ∈ p.requires, pre.free = false →
      Core.Expression.eval s.env.factory (bindHeap σ₀ s.heap) (eraseExpr (Cx Γ) pre.cond) ≠
        some (HasBool.ffVal (P := Core.Expression) s.env.factory)) (hnd : lhs.Nodup)
    (hrd : ReadValues s.env.factory sE.env.store (p.outputs.map Prod.fst) outs)
    (hgb : GlobalsBack (Cx Γ) s.env.factory p s.env.store sE.env.store σG)
    (hrel : List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory σG) lhs outs)
    (hup : UpdateStates σG lhs outs σ')
    (ih : BodyGoal Γ p (CState.init ⟨σ₀, s.env.factory⟩ s.heap) evs (.returned sE)) :
    CallGoal Γ s lhs n args md { s with env := { s.env with store := σ' }, heap := sE.heap }
      (requiresEvents (Cx Γ) p md s.env.factory (bindHeap σ₀ s.heap) ++
        checkEvents (Cx Γ) (entryChecks (Cx Γ) p) s.env.factory (heapStore σ₀ s.heap) ++ evs ++
          ensuresEvents (Cx Γ) p.ensures (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀
            sE) := by
  rintro tt s' ann htt hl ha hca hts hwf hsv hm hsf hst
  have hp : p ∈ Γ.procedures := List.mem_of_find?_eq_some hfp
  have hfp' : (Cx' Γ).findProcedure? n = some (lowerProc Γ p) := by
    rw [SimCtx.findProcedure_eq, hfp]; rfl
  obtain ⟨-, hin, hout, hreq, -, -, -, -, habs'⟩ := lowerProc_same Γ p
  obtain ⟨b, hb⟩ := body_of_concrete habs
  obtain rfl := hc.globalsBack_eq hgb
  have hts₀ := callFrame_typed' hc.typed (Γ := Cx Γ) hfp hb hcf hts (hc.globalsAnn ann) hca
  obtain ⟨r', evs', hrb', hrelE, hres⟩ := ih b hp hb rfl hwf hsv hm hts₀
    ⟨rfl, hss, hsf.2.2⟩ (callFrame_free hc hfp hcf)
  obtain ⟨sE', rfl, ttE, hstE⟩ : ∃ sE', r' = .returned sE' ∧ ∃ ttE, StRel ttE sE sE' := by
    cases r' with
    | returned sE' => exact ⟨sE', rfl, hres⟩
    | raised => exact absurd hres id
  have hcf' := callFrame_agree hc hst.agree hcf hin hout hl ha
  rw [← hst.factory] at hcf'
  have hrd' : ReadValues s'.env.factory sE'.env.store
      ((lowerProc Γ p).outputs.map Prod.fst) outs := by
    rw [hout, hst.factory]
    refine readValues_agree hstE.agree hrd fun y hy => ?_
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hy
    exact hc.param_ok hp (List.mem_append_right _ ho)
  have hrel' := storedTys_agree hst.agree hrel hl
  rw [← hst.factory] at hrel'
  obtain ⟨σL', hup', hL, hk⟩ := updateStates_agree hst.agree hup hl
  have hss' : StoreSafe s'.env.factory s'.heap σ₀ := by rw [hst.factory, hst.heap]; exact hss
  have hnu' : n = nullableValueName → ∀ pre ∈ (lowerProc Γ p).requires, pre.free = false →
      Core.Expression.eval s'.env.factory (bindHeap σ₀ s'.heap) (eraseExpr (Cx' Γ) pre.cond) ≠
        some (HasBool.ffVal (P := Core.Expression) s'.env.factory) := fun hn pre hpre hfr => by
    rw [SimCtx.eraseExpr_eq, hst.factory, hst.heap]; exact hnu hn pre (hreq ▸ hpre) hfr
  have hrb'' : RunBody (Cx' Γ) (lowerProc Γ p) (CState.init ⟨σ₀, s'.env.factory⟩ s'.heap) evs'
      (.returned sE') := by
    rw [hst.factory, hst.heap]; exact hrb'
  refine ⟨_, _, .normal hfp' (habs'.trans habs) hcf' hss' hnu' hrb'' hnd hrd'
    (hc.globalsBack' _ _ _ _) hrel' hup', ?_, stRel_updates htt hst hl hup hL hk hstE.heap⟩
  rw [requiresEvents_eq, (hc.checks hp).1.1, (hc.checks hp).2.1, hst.factory, hst.heap]
  exact ((EvRel.refl _).append (EvRel.refl _) |>.append hrelE).append
    (ensures_rel (hSF := hc.noState) (hc.ensures_names hp) (hc.contractsPure p hp).2.1
      (hc.ensures_stamps hp) hstE)

/-- **A call of the input whose callee ends with an exception is simulated by the same call**
(`CallGoal`), when the callee's run is (`BodyGoal`). -/
theorem callGoal_raised (hc : SimCtx Γ) {s : CState} {lhs : List Core.Expression.Ident}
    {n : ProcName} {args : List Expr} {md : MD} {p : Procedure} {σ₀ : Store}
    {evs : Trace Core.Expression} {sE : CState} {v : SemValue} {σG : Store}
    (hfp : (Cx Γ).findProcedure? n = some p) (habs : p.isAbstract = false)
    (hcf : CallFrame (Cx Γ) s.env.factory s.env.store p args lhs σ₀)
    (hss : StoreSafe s.env.factory s.heap σ₀)
    (hnu : n = nullableValueName → ∀ pre ∈ p.requires, pre.free = false →
      Core.Expression.eval s.env.factory (bindHeap σ₀ s.heap) (eraseExpr (Cx Γ) pre.cond) ≠
        some (HasBool.ffVal (P := Core.Expression) s.env.factory)) (hnd : lhs.Nodup)
    (hgb : GlobalsBack (Cx Γ) s.env.factory p s.env.store sE.env.store σG)
    (ih : BodyGoal Γ p (CState.init ⟨σ₀, s.env.factory⟩ s.heap) evs (.raised sE v)) :
    CallGoal Γ s lhs n args md
      { s with env := { s.env with store := σG }, heap := sE.heap, exn := some v }
      (requiresEvents (Cx Γ) p md s.env.factory (bindHeap σ₀ s.heap) ++
        checkEvents (Cx Γ) (entryChecks (Cx Γ) p) s.env.factory (heapStore σ₀ s.heap) ++ evs) := by
  rintro tt s' ann htt hl ha hca hts hwf hsv hm hsf hst
  have hp : p ∈ Γ.procedures := List.mem_of_find?_eq_some hfp
  have hfp' : (Cx' Γ).findProcedure? n = some (lowerProc Γ p) := by
    rw [SimCtx.findProcedure_eq, hfp]; rfl
  obtain ⟨-, hin, hout, hreq, -, -, -, -, habs'⟩ := lowerProc_same Γ p
  obtain ⟨b, hb⟩ := body_of_concrete habs
  obtain rfl := hc.globalsBack_eq hgb
  have hts₀ := callFrame_typed' hc.typed (Γ := Cx Γ) hfp hb hcf hts (hc.globalsAnn ann) hca
  obtain ⟨r', evs', hrb', hrelE, hres⟩ := ih b hp hb rfl hwf hsv hm hts₀
    ⟨rfl, hss, hsf.2.2⟩ (callFrame_free hc hfp hcf)
  obtain ⟨sE', rfl, ttE, hstE⟩ : ∃ sE', r' = .raised sE' v ∧ ∃ ttE, StRel ttE sE sE' := by
    cases r' with
    | returned => exact absurd hres id
    | raised sE' v' => obtain ⟨rfl, h⟩ := hres; exact ⟨sE', rfl, h⟩
  have hcf' := callFrame_agree hc hst.agree hcf hin hout hl ha
  rw [← hst.factory] at hcf'
  have hss' : StoreSafe s'.env.factory s'.heap σ₀ := by rw [hst.factory, hst.heap]; exact hss
  have hnu' : n = nullableValueName → ∀ pre ∈ (lowerProc Γ p).requires, pre.free = false →
      Core.Expression.eval s'.env.factory (bindHeap σ₀ s'.heap) (eraseExpr (Cx' Γ) pre.cond) ≠
        some (HasBool.ffVal (P := Core.Expression) s'.env.factory) := fun hn pre hpre hfr => by
    rw [SimCtx.eraseExpr_eq, hst.factory, hst.heap]; exact hnu hn pre (hreq ▸ hpre) hfr
  have hrb'' : RunBody (Cx' Γ) (lowerProc Γ p) (CState.init ⟨σ₀, s'.env.factory⟩ s'.heap) evs'
      (.raised sE' v) := by
    rw [hst.factory, hst.heap]; exact hrb'
  refine ⟨_, _, .raised hfp' (habs'.trans habs) hcf' hss' hnu' hrb'' hnd
    (hc.globalsBack' _ _ _ _), ?_,
    ⟨hst.factory, hstE.heap, hst.agree, hst.free, hst.temps, rfl, hst.times⟩⟩
  rw [requiresEvents_eq, (hc.checks hp).1.1, (hc.checks hp).2.1, hst.factory, hst.heap]
  exact (EvRel.refl _).append (EvRel.refl _) |>.append hrelE

/-- **A call of the input of an abstract procedure is simulated by the same call** (`CallGoal`). -/
theorem callGoal_abstract (hc : SimCtx Γ) {s : CState} {lhs : List Core.Expression.Ident}
    {n : ProcName} {args : List Expr} {md : MD} {p : Procedure} {σ₀ σ₁ : Store}
    {outs : List SemValue} {σG σ' : Store} {h' : SemValue}
    (hfp : (Cx Γ).findProcedure? n = some p) (habs : p.isAbstract = true)
    (hcf : CallFrame (Cx Γ) s.env.factory s.env.store p args lhs σ₀)
    (hss : StoreSafe s.env.factory s.heap σ₀) (hhav : Havoc (Cx Γ) s.env.factory p σ₀ σ₁)
    (hht : IsOfTy s.env.factory h' heapTy) (hgr : CortexGrows (Cx Γ) s.env.factory s.heap h')
    (hss₁ : StoreSafe s.env.factory h' σ₁)
    (hnd : lhs.Nodup) (hrd : ReadValues s.env.factory σ₁ (p.outputs.map Prod.fst) outs)
    (hgb : GlobalsBack (Cx Γ) s.env.factory p s.env.store σ₁ σG)
    (hrel : List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory σG) lhs outs)
    (hup : UpdateStates σG lhs outs σ') :
    CallGoal Γ s lhs n args md { s with env := { s.env with store := σ' }, heap := h' }
      (requiresEvents (Cx Γ) p md s.env.factory (bindHeap σ₀ s.heap) ++
        checkEvents (Cx Γ) (entryChecks (Cx Γ) p) s.env.factory (heapStore σ₀ s.heap) ++
        assumeEnsuresEvents (Cx Γ) p s.env.factory σ₀ s.heap (bindHeap σ₁ h')) := by
  rintro tt s' ann htt hl ha - - - - - - hst
  have hp : p ∈ Γ.procedures := List.mem_of_find?_eq_some hfp
  have hfp' : (Cx' Γ).findProcedure? n = some (lowerProc Γ p) := by
    rw [SimCtx.findProcedure_eq, hfp]; rfl
  obtain ⟨-, hin, hout, -, hens, -, -, -, habs'⟩ := lowerProc_same Γ p
  obtain rfl := hc.globalsBack_eq hgb
  have hcf' := callFrame_agree hc hst.agree hcf hin hout hl ha
  rw [← hst.factory] at hcf'
  obtain ⟨σL', hup', hL, hk⟩ := updateStates_agree hst.agree hup hl
  have hhav' : Havoc (Cx' Γ) s'.env.factory (lowerProc Γ p) σ₀ σ₁ := by
    simp only [Havoc, writtenGlobals, show (Cx Γ).globals = [] from hc.glob,
      show (Cx' Γ).globals = [] from hc.glob, hout, hst.factory] at hhav ⊢
    exact hhav
  have hrd' : ReadValues s'.env.factory σ₁ ((lowerProc Γ p).outputs.map Prod.fst) outs := by
    rw [hout, hst.factory]; exact hrd
  have hrel' := storedTys_agree hst.agree hrel hl
  rw [← SimCtx.cortexGrows_eq] at hgr
  rw [← hst.factory] at hrel' hht hss₁ hgr hss
  rw [← hst.heap] at hss hgr
  refine ⟨_, _, .abstract hfp' (habs'.trans habs) hcf' hss hhav' hht hgr hss₁
    hnd hrd' (hc.globalsBack' _ _ _ _) hrel' hup', ?_, stRel_updates htt hst hl hup hL hk rfl⟩
  have hensE : assumeEnsuresEvents (Cx' Γ) (lowerProc Γ p) s'.env.factory σ₀ s'.heap
      (bindHeap σ₁ h') = assumeEnsuresEvents (Cx Γ) p s.env.factory σ₀ s.heap (bindHeap σ₁ h') := by
    rw [cx'_eq, assumeEnsuresEvents_procs, hst.factory, hst.heap]; rfl
  rw [requiresEvents_eq, hensE, (hc.checks hp).1.1, (hc.checks hp).2.1, hst.factory, hst.heap]
  exact EvRel.refl _

end Calls

/-! ## Lists by positions -/

/-- A list whose positions with the same element are equal has distinct elements. -/
theorem nodup_of_getElem? {α : Type _} :
    ∀ {l : List α}, (∀ (i j : Nat) a, l[i]? = some a → l[j]? = some a → i = j) → l.Nodup
  | [], _ => .nil
  | a :: l, h => by
    refine List.nodup_cons.2 ⟨fun hm => ?_, nodup_of_getElem? fun i j b hi hj => ?_⟩
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
      exact absurd (h 0 (k + 1) a rfl (by simpa using hk)) (by omega)
    · have := h (i + 1) (j + 1) b (by simpa using hi) (by simpa using hj)
      omega

/-- An update of distinct names writes each its value. -/
theorem updateStates_get {σ σ' : Store} {xs : List Core.Expression.Ident} {vs : List SemValue}
    (h : UpdateStates σ xs vs σ') (hnd : xs.Nodup) :
    ∀ (n : Nat) x v, xs[n]? = some x → vs[n]? = some v → σ' x = some v := by
  induction h with
  | update_none => intro n x v hx; simp at hx
  | @update_some σ₀ x₀ v₀ σ₁ xs vs σ₂ h₁ h₂ ih =>
    rw [List.nodup_cons] at hnd
    intro n x v hx hv
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hv
      subst hx hv
      rw [HeapExplicit.updateStates_keep h₂ hnd.1]
      cases h₁ with | update _ hs _ => exact hs
    | succ n => exact ih hnd.2 n x v (by simpa using hx) (by simpa using hv)

/-- Names that are all bound can be updated with as many values. -/
theorem updateStates_exists :
    ∀ {σ : Store} {xs : List Core.Expression.Ident} {vs : List SemValue},
      xs.length = vs.length → (∀ x ∈ xs, (σ x).isSome) → ∃ σ', UpdateStates σ xs vs σ'
  | σ, [], [], _, _ => ⟨σ, .update_none⟩
  | σ, x :: xs, v :: vs, hl, hb => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hb x (.head _))
    obtain ⟨σ', h⟩ := updateStates_exists (σ := σ.update x v) (xs := xs) (vs := vs)
      (by simpa using hl) fun y hy => by
        by_cases hyx : y = x
        · subst hyx; simp [SemanticStore.update]
        · simp only [SemanticStore.update, hyx, ↓reduceIte]; exact hb y (.tail _ hy)
    exact ⟨σ', .update_some (updateState_update v hw) h⟩
  | _, [], _ :: _, hl, _ => by simp at hl
  | _, _ :: _, [], hl, _ => by simp at hl

/-- Evaluated expressions, position by position. -/
theorem evalExpressions_iff {f : Fac} {σ : Store} {es : List Core.Expression.Expr} {vs : List SemValue} :
    EvalExpressions f σ es vs ↔ List.Rel₂ (fun e v => SemanticStore.varsDefined
      (· ∈ HasFvars.getFvars (P := Core.Expression) e) σ ∧
          Core.Expression.eval f σ e = some v) es vs := by
  constructor
  · intro h
    induction h with
    | eval_none => exact .nil
    | eval_some hd hv _ ih => exact .cons ⟨hd, hv⟩ ih
  · intro h
    induction h with
    | nil => exact .eval_none
    | cons hh _ ih => exact .eval_some hh.1 hh.2 ih

/-! ## Lowered calls -/

/-- The arguments `sts` with temporaries and the positions `pts` of a call of `p` into `lhs` with
arguments `args`: those of `snapPositions`, with distinct temporaries, and those of
`copyPositions`, of a call whose targets of `copyPositions` are targets once. -/
@[expose] def GroupOK (p : Procedure) (lhs : List Core.Expression.Ident) (args : List Expr)
    (sts : List St) (pts : List Pt) : Prop :=
  pts = copyPositions p lhs args ∧ sts.map Prod.fst = snapPositions p lhs args ∧
    (sts.map Prod.snd).Nodup ∧ (∀ st ∈ sts, IsTemp (ident st.2) = true) ∧
    targetRepeats p lhs args = false

/-- The facts about a lowered call: each position is an in-out position of the callee whose
argument and target exist, with the input's type, and the positions of the targets are distinct;
each argument with a temporary is the argument at its index, with the input's type there, at
distinct indices and with distinct temporaries; an argument without a temporary that reads the
target of a position is at that position's index, which no other position has. -/
theorem GroupOK.facts {p : Procedure} {lhs : List Core.Expression.Ident} {args : List Expr}
    {sts : List St} {pts : List Pt} (h : GroupOK p lhs args sts pts) :
    (∀ pt ∈ pts, (pt.1, pt.2.1) ∈ inoutPositions p ∧ args[pt.1]? = some pt.2.2.1 ∧
      lhs[pt.2.1]? = some pt.2.2.2.1 ∧ (∃ n, p.inputs[pt.1]? = some (n, pt.2.2.2.2))) ∧
    (pts.map (·.2.1)).Nodup ∧
    (∀ st ∈ sts, args[st.1.1]? = some st.1.2.1 ∧ (∃ n, p.inputs[st.1.1]? = some (n, st.1.2.2)) ∧
      IsTemp (ident st.2) = true) ∧
    (sts.map (·.1.1)).Nodup ∧ (sts.map (·.2)).Nodup ∧
    ∀ k e xt, args[k]? = some e → p.inputs[k]? = some xt → (∀ st ∈ sts, st.1.1 ≠ k) →
      ∀ pt ∈ pts, ∀ y ∈ LocExpr.hfvs e .current binderReads, y = pt.2.2.2.1 →
        pt.1 = k ∧ ∀ pt' ∈ pts, pt'.1 = k → pt'.2.1 = pt.2.1 := by
  obtain ⟨rfl, hs, hnd, htm, -⟩ := h
  have hsm : ∀ st ∈ sts, st.1 ∈ snapPositions p lhs args := fun st hst =>
    hs ▸ List.mem_map_of_mem hst
  refine ⟨fun pt hpt => (mem_copyPositions hpt).imp_right fun h => ⟨h.1, h.2.1, h.2.2.1⟩,
    copyPositions_nodup p lhs args, fun st hst => ?_, ?_, hnd, ?_⟩
  · obtain ⟨⟨k, b, ty⟩, t⟩ := st
    obtain ⟨h1, h2, -⟩ := mem_snapPositions (hsm _ hst)
    exact ⟨h1, h2, htm _ hst⟩
  · have := snapPositions_nodup p lhs args
    rw [← hs, List.map_map] at this
    exact this
  · intro k e xt he hx hn pt hpt y hy hyx
    have h0 := needsSnap_of_not_mem he hx fun s hs' hk => by
      rw [← hs] at hs'
      obtain ⟨st, hst, rfl⟩ := List.mem_map.1 hs'
      exact hn st hst hk
    have h1 := List.any_eq_false.1 h0 pt hpt
    have hr : reads e pt.2.2.2.1 = true := by
      simp only [reads, List.any_eq_true, beq_iff_eq]; exact ⟨y, hy, by rw [hyx]⟩
    rw [hr, Bool.true_and, Bool.or_eq_true, not_or, bne_iff_ne, Decidable.not_not,
      List.any_eq_true] at h1
    refine ⟨h1.1, fun pt' hpt' hk => Decidable.byContradiction fun hj => h1.2 ⟨pt', hpt', ?_⟩⟩
    simp [hk, hj]

/-- The targets of the positions of a lowered call with distinct targets are distinct. -/
theorem GroupOK.targets_nodup {p : Procedure} {lhs : List Core.Expression.Ident} {args : List Expr}
    {sts : List St} {pts : List Pt} (hg : GroupOK p lhs args sts pts) (hnd : lhs.Nodup) :
    (pts.map (·.2.2.2.1)).Nodup := by
  obtain ⟨hf, hj, -⟩ := hg.facts
  rw [List.Nodup, List.pairwise_map] at hj ⊢
  refine hj.imp_of_mem fun {a b} ha hb hab he => hab ?_
  have h1 := (hf a ha).2.2.1
  have h2 := (hf b hb).2.2.1
  rw [he] at h1
  exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 h1).1 hnd).1 (h1.trans h2.symm)

/-- The arguments of a lowered call at a position: the target of a position there, or the
call's argument. -/
theorem groupArgs_getElem? (args : List Expr) (pts : List Pt) (n : Nat) :
    (∃ pt ∈ pts, pt.1 = n ∧
        (groupArgs args pts)[n]? = args[n]?.map fun _ => mkFvar pt.2.2.2.1.name) ∨
      ((∀ pt ∈ pts, pt.1 ≠ n) ∧ (groupArgs args pts)[n]? = args[n]?) :=
  getElem?_foldl_set (fun pt : Pt => pt.1) (fun pt => mkFvar pt.2.2.2.1.name) pts args n

/-- The arguments with temporaries at a position: the temporary of an argument there, or the
call's argument. -/
theorem snapArgs_getElem? (args : List Expr) (sts : List St) (n : Nat) :
    (∃ st ∈ sts, st.1.1 = n ∧ (snapArgs args sts)[n]? = args[n]?.map fun _ => mkFvar st.2) ∨
      ((∀ st ∈ sts, st.1.1 ≠ n) ∧ (snapArgs args sts)[n]? = args[n]?) :=
  getElem?_foldl_set (fun st : St => st.1.1) (fun st => mkFvar st.2) sts args n

/-- The positions of a lowered call are in-out: the output at the target's position is an
input. -/
theorem GroupOK.output_input {p : Procedure} {lhs : List Core.Expression.Ident} {args : List Expr}
    {sts : List St} {pts : List Pt} (hg : GroupOK p lhs args sts pts) {pt : Pt} (hpt : pt ∈ pts)
    {o : Core.Expression.Ident × LTy} (ho : p.outputs[pt.2.1]? = some o) :
    p.inputs.any (·.1 == o.1) = true := by
  obtain ⟨o', xt, ho', hxt, hn⟩ := mem_inoutPositions ((hg.facts).1 pt hpt).1
  rw [ho] at ho'
  cases ho'
  exact List.any_eq_true.2 ⟨xt, List.mem_of_getElem? hxt, by rw [ident_ext hn]; simp⟩

/-- A target of an output that is not an input, of a call with distinct targets, is no target of
a position of the lowered call. -/
theorem GroupOK.outOnly_ne {p : Procedure} {lhs : List Core.Expression.Ident} {args : List Expr}
    {sts : List St} {pts : List Pt} (hg : GroupOK p lhs args sts pts) (hnd : lhs.Nodup)
    {y : Core.Expression.Ident} (hy : y ∈ outOnlyLhs p lhs) : ∀ pt ∈ pts, y ≠ pt.2.2.2.1 := by
  intro pt hpt he
  subst he
  simp only [outOnlyLhs, List.mem_map, List.mem_filter] at hy
  obtain ⟨⟨y', o⟩, ⟨hm, hq⟩, hy'⟩ := hy
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hm
  rw [List.getElem?_zip_eq_some] at hn
  obtain ⟨hn1, hn2⟩ := hn
  simp only at hy'
  subst hy'
  have hx := ((hg.facts).1 pt hpt).2.2.1
  have hlt : n < lhs.length := (List.getElem?_eq_some_iff.1 hn1).1
  have hnj : n = pt.2.1 := (List.Nodup.getElem?_inj hlt hnd).1 (hn1.trans hx.symm)
  subst hnj
  rw [List.getElem?_map] at hn2
  obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.1 hn2
  simp [hg.output_input hpt ho'] at hq

section Group

variable {Γ : UnorderedProgram} {p : Procedure} {lhs : List Core.Expression.Ident}
  {args : List Expr} {pts : List Pt}

/-- A name, as a variable, erased, is itself. -/
theorem eraseExpr_mkFvar (Γ₀ : UnorderedProgram) (t : String) :
    eraseExpr Γ₀ (mkFvar t) = (LExpr.read Core.coreLoc (ident t) none : Core.Expression.Expr) :=
  (rfl)

/-- A name that holds a value evaluates to it. -/
theorem eval_mkFvar {f : Fac} {σ : Store} {t : String} {v : SemValue}
    (h : σ (ident t) = some v) (hv : v.tc = f.model.tcInterp) :
    Core.Expression.eval f σ (LExpr.read Core.coreLoc (ident t) none) = some v :=
  LExpr.denoteEval_fvar (T := Core.CoreLParams) (M := f) h hv

/-- The only variable of a name, as a variable, is itself. -/
theorem getFvars_mkFvar (t : String) :
    HasFvars.getFvars (P := Core.Expression)
      (LExpr.read Core.coreLoc (ident t) none : Core.Expression.Expr) = [ident t] := by
  simp only [HasFvars.getFvars]
  rw [getVars_eq_freeVars_idents]
  simp

/-- The only variable of a temporary is itself. -/
theorem getFvars_mkFvar' (t : String) :
    HasFvars.getFvars (P := CortexExpression) (mkFvar t) = [ident t] := by
  simp [HasFvars.getFvars, mkFvar, ident, LocShape.vars, Location.selfVars]

/-- An expression has the same value in stores that agree on what its erasure reads. -/
theorem eval_congr_on {Γ₀ : UnorderedProgram} {f : Fac} {σ σ' : Store} {e : Expr}
    (h : ∀ x ∈ LocExpr.hfvs e .current Γ₀.sfReads, σ' x = σ x) :
    Core.Expression.eval f σ' (eraseExpr Γ₀ e) = Core.Expression.eval f σ (eraseExpr Γ₀ e) := by
  refine LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun x ty hx => h x ?_
  refine (CopyAssignedInputs.getFvars_eraseExpr Γ₀ e x).1 ?_
  simp only [HasFvars.getFvars]
  rw [getVars_eq_freeVars_idents]
  exact List.mem_map.2 ⟨_, hx, rfl⟩

/-- Values read from stores that agree on the names read are the same. -/
theorem readValues_congr {f : Fac} {σ σ' : Store} :
    ∀ {ys : List Core.Expression.Ident} {vs : List SemValue}, ReadValues f σ ys vs →
      (∀ y ∈ ys, σ' y = σ y) → ReadValues f σ' ys vs
  | _, _, .read_none, _ => .read_none
  | _, _, .read_some hx hv hr, hy =>
    .read_some ((hy _ (.head _)).trans hx) hv (readValues_congr hr fun y h => hy y (.tail _ h))

/-- **A call frame entered with other arguments.** A call frame of a call from a store, entered
from a store `σp` with arguments each of which has in `σp`, with its variables defined, the value
the call's argument there has, and with the targets of the outputs that are no inputs as before,
is the same frame. -/
theorem callFrame_congr (hc : SimCtx Γ) {f : Fac} {σ σp σ₀ : Store} {p' : Procedure}
    {args' : List Expr} (hcf : CallFrame (Cx' Γ) f σ p' args lhs σ₀)
    (hlen : args'.length = args.length)
    (hargs : ∀ (n : Nat) e' e v, args'[n]? = some e' → args[n]? = some e →
      Core.Expression.eval f σ (eraseExpr (Cx' Γ) e) = some v →
      SemanticStore.varsDefined
          (· ∈ HasFvars.getFvars (P := Core.Expression) (eraseExpr (Cx' Γ) e)) σ →
      SemanticStore.varsDefined
          (· ∈ HasFvars.getFvars (P := Core.Expression) (eraseExpr (Cx' Γ) e')) σp ∧
        Core.Expression.eval f σp (eraseExpr (Cx' Γ) e') = some v)
    (hkeep : ∀ y ∈ outOnlyLhs p' lhs, σp y = σ y) :
    CallFrame (Cx' Γ) f σp p' args' lhs σ₀ := by
  obtain ⟨gvals, ins, outs, σG, σI, hrg, hig, hev, hii, hro, hio⟩ := hcf
  refine ⟨gvals, ins, outs, σG, σI,
      by rw [hc.callGlobals_nil'] at hrg ⊢; cases hrg; exact .read_none,
    hig, ?_, hii, readValues_congr hro hkeep, hio⟩
  rw [evalExpressions_iff] at hev ⊢
  refine List.Rel₂.of_getElem? (by simpa [hlen] using hev.length_eq) fun n e v he hv => ?_
  rw [List.getElem?_map] at he
  obtain ⟨g', hg', rfl⟩ := Option.map_eq_some_iff.1 he
  have hlt : n < args.length := hlen ▸ (List.getElem?_eq_some_iff.1 hg').1
  obtain ⟨g, hg⟩ : ∃ g, args[n]? = some g := ⟨args[n], List.getElem?_eq_getElem hlt⟩
  obtain ⟨hd, hvv⟩ := hev.get? n (by rw [List.getElem?_map, hg]; rfl) hv
  exact hargs n g' g v hg' hg hvv hd

/-- An update binds only names bound before it. -/
theorem updateStates_bound {σ σ' : Store} {xs : List Core.Expression.Ident} {vs : List SemValue}
    (h : UpdateStates σ xs vs σ') : ∀ x ∈ xs, (σ x).isSome := by
  induction h with
  | update_none => nofun
  | @update_some σ₀ x₀ v₀ σ₁ xs vs σ₂ h₁ _ ih =>
    intro x hx
    cases h₁ with
    | update h0 _ hr =>
      rcases List.mem_cons.1 hx with rfl | hx
      · simp [h0]
      · have := ih x hx
        by_cases hxe : x₀ = x
        · subst hxe; simp [h0]
        · rwa [hr x hxe] at this

/-- **The results of a call written from another store.** A call with distinct targets that
writes its results of the types of the values they overwrite, from a store `σ`, whose results have
the types of the values a store `σp` holds at the targets where `σp` differs from `σ`, which it
binds: from `σp` the call writes the same results, of the same types, to a store that holds the
results at the targets and `σp`'s values elsewhere. -/
theorem results_congr (hnd : lhs.Nodup) {f : Fac} {σ σ'' σp : Store} {outs : List SemValue}
    {D : Core.Expression.Ident → Prop}
    (hrel : List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) f σ) lhs outs)
    (hup : UpdateStates σ lhs outs σ'') (hkeep : ∀ y, ¬ D y → σp y = σ y)
    (hbound : ∀ y ∈ lhs, D y → (σp y).isSome)
    (hres : ∀ y ∈ lhs, D y → ∀ r, σ'' y = some r →
      HasVal.valueOfStoredTy (P := Core.Expression) f σp y r) :
    ∃ σ₃, List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) f σp) lhs outs ∧
      UpdateStates σp lhs outs σ₃ ∧ (∀ y ∈ lhs, σ₃ y = σ'' y) ∧ ∀ y, y ∉ lhs → σ₃ y = σp y := by
  classical
  have hrel' : List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) f σp) lhs outs := by
    refine List.Rel₂.of_getElem? hrel.length_eq fun n y r hy hr => ?_
    by_cases hD : D y
    · exact hres y (List.mem_of_getElem? hy) hD r (updateStates_get hup hnd n _ r hy hr)
    · exact storedTy_at (hrel.get? n hy hr) (hkeep y hD)
  obtain ⟨σ₃, hup'⟩ := updateStates_exists (σ := σp) hrel.length_eq fun y hy => by
    by_cases hD : D y
    · exact hbound y hy hD
    · rw [hkeep y hD]; exact updateStates_bound hup y hy
  refine ⟨σ₃, hrel', hup', fun y hyl => ?_, fun y hyl => HeapExplicit.updateStates_keep hup' hyl⟩
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hyl
  obtain ⟨r, hr, -⟩ := hrel.getElem?_some hn
  rw [updateStates_get hup' hnd n y r hn hr, updateStates_get hup hnd n y r hn hr]

/-- The callee's state after a call that copies back no global is the caller's. -/
theorem globalsBack_nil {Γ₀ : UnorderedProgram} {f : Fac} {q : Procedure} {σ σE σG : Store}
    (hg : callGlobals Γ₀ q = []) (h : GlobalsBack Γ₀ f q σ σE σG) : σG = σ := by
  obtain ⟨gv, hr, hu⟩ := h
  rw [hg] at hr hu
  cases hr; cases hu; rfl

/-- A configuration of a run in a CFG none of whose blocks has `throws`, or a normal return. -/
private def NoThrows : CConfig → Prop
  | .atBlock cfg _ _ | .inBlock cfg _ _ _ _ => ∀ tb ∈ cfg.blocks, tb.2.throws = none
  | .returned _ => True
  | .raised _ _ => False

/-- A block of a CFG none of whose blocks has `throws` has none. -/
private theorem lookup_throws {cfg : CFG Label IBlock} {t : Label} {blk : IBlock}
    (hc : ∀ tb ∈ cfg.blocks, tb.2.throws = none) (hl : cfg.blocks.lookup t = some blk) :
    blk.throws = none := by
  obtain ⟨l₁, l₂, he, -⟩ := List.lookup_eq_some_iff.1 hl
  exact hc (t, blk) (by rw [he]; simp)

/-- A step keeps a configuration in a CFG without `throws`, or ends in a normal return. -/
private theorem NoThrows.step {Γ₀ : UnorderedProgram}
    {E : CState → IRCmd → CState → Trace Core.Expression → Prop} {c c' : CConfig}
    {evs : Trace Core.Expression} (h : StepCortex Γ₀ E c evs c') (hc : NoThrows c) :
    NoThrows c' := by
  cases h with
  | base h => cases h <;> first | exact hc | trivial
  | cmd_caught => exact hc
  | cmd_uncaught_throws _ _ _ hl _ hth => rw [lookup_throws hc hl] at hth; cases hth
  | cmd_uncaught_nothrows => trivial
  | unwrapNull => exact hc

/-- **A procedure without `throws` does not raise.** -/
theorem runBody_not_raised {Γ₀ : UnorderedProgram} {q : Procedure} {s₀ sE : CState}
    {evs : Trace Core.Expression} {v : SemValue} (hq : q.throws = none)
    (h : RunBody Γ₀ q s₀ evs (.raised sE v)) : False := by
  cases h with
  | raised _ htr =>
    have key : ∀ {c c' : CConfig} {τ : Trace Core.Expression},
        ReflTransTrace (StepCortex Γ₀ (EvalIRCmd Γ₀)) c τ c' → NoThrows c → NoThrows c' := by
      intro c c' τ htr
      induction htr with
      | refl => exact id
      | step _ _ _ _ _ hs _ ih => exact fun hc => ih (hc.step hs)
    refine key htr fun tb htb => ?_
    obtain ⟨⟨l, blk⟩, -, rfl⟩ := List.mem_map.1 htb
    exact hq

/-- **A call made from another store with other arguments.** A call of the output, made from a
store `σp` that differs from the call's store only at names `D`, with arguments whose values in
`σp` are those of the call's, that binds the targets in `D` to values of the types of the results
the call writes there, and has no target of an output that is no input in `D`, writes the same
results with the same events, to a store that agrees with the call's at the targets and off `D`,
and holds `σp`'s values off the targets. -/
theorem callProc_congr (hc : SimCtx Γ) {q : ProcName} (hfp : (Cx Γ).findProcedure? q = some p)
    {s' s₃ : CState} {md : MD} {evs : Trace Core.Expression} {args' : List Expr}
    (hcall : CallProc (Cx' Γ) s' lhs q args md s₃ evs) {σp : Store}
    {D : Core.Expression.Ident → Prop} (hlen : args'.length = args.length)
    (hargs : ∀ (n : Nat) e' e v, args'[n]? = some e' → args[n]? = some e →
      Core.Expression.eval s'.env.factory s'.env.store (eraseExpr (Cx' Γ) e) = some v →
      SemanticStore.varsDefined (· ∈ HasFvars.getFvars (P := Core.Expression) (eraseExpr (Cx' Γ) e))
        s'.env.store →
      SemanticStore.varsDefined
          (· ∈ HasFvars.getFvars (P := Core.Expression) (eraseExpr (Cx' Γ) e')) σp ∧
        Core.Expression.eval s'.env.factory σp (eraseExpr (Cx' Γ) e') = some v)
    (hkeep : ∀ y, ¬ D y → σp y = s'.env.store y) (hout : ∀ y ∈ outOnlyLhs p lhs, ¬ D y)
    (hbound : ∀ y ∈ lhs, D y → (σp y).isSome)
    (hres : ∀ y ∈ lhs, D y → ∀ r, s₃.env.store y = some r →
      HasVal.valueOfStoredTy (P := Core.Expression) s'.env.factory σp y r) :
    ∃ σ₃, CallProc (Cx' Γ) { s' with env := { s'.env with store := σp } } lhs q args' md
        { s₃ with env := { s₃.env with store := σ₃ } } evs ∧
      (∀ y, (y ∈ lhs ∨ ¬ D y) → σ₃ y = s₃.env.store y) ∧ ∀ y, y ∉ lhs → σ₃ y = σp y := by
  have hfp' : (Cx' Γ).findProcedure? q = some (lowerProc Γ p) := by
    rw [SimCtx.findProcedure_eq, hfp]; rfl
  obtain ⟨-, hin, hout', -, -, hthr, -⟩ := lowerProc_same Γ p
  have hoo : outOnlyLhs (lowerProc Γ p) = outOnlyLhs p := by
    funext l; simp only [outOnlyLhs, hin, hout']
  have hko : ∀ y ∈ outOnlyLhs (lowerProc Γ p) lhs, σp y = s'.env.store y := fun y hy =>
    hkeep y (hout y (hoo ▸ hy))
  cases hcall with
  | normal hfp₂ habs hcf hss hnu hrb hnd hrd hgb hrel hup =>
    rw [hfp'] at hfp₂; cases hfp₂
    obtain rfl := globalsBack_nil (hc.callGlobals_nil' _) hgb
    obtain ⟨σ₃, hrel', hup', hl, hn⟩ := results_congr hnd hrel hup hkeep hbound hres
    have hcf' := callFrame_congr (σp := σp) hc hcf hlen hargs hko
    refine ⟨σ₃, .normal (s := { s' with env := { s'.env with store := σp } }) hfp' habs hcf' hss
      hnu hrb hnd hrd (hc.globalsBack' _ _ _ _) hrel' hup', fun y hy => hy.elim (hl y) fun hy => ?_,
      hn⟩
    by_cases hyl : y ∈ lhs
    · exact hl y hyl
    · rw [hn y hyl, hkeep y hy]; exact (HeapExplicit.updateStates_keep hup hyl).symm
  | raised hfp₂ _ _ _ _ hrb =>
    rw [hfp'] at hfp₂; cases hfp₂
    exact (runBody_not_raised (hthr.trans (hc.throws p (List.mem_of_find?_eq_some hfp))) hrb).elim
  | abstract hfp₂ habs hcf hss hhav hht hgr hss₁ hnd hrd hgb hrel hup =>
    rw [hfp'] at hfp₂; cases hfp₂
    obtain rfl := globalsBack_nil (hc.callGlobals_nil' _) hgb
    obtain ⟨σ₃, hrel', hup', hl, hn⟩ := results_congr hnd hrel hup hkeep hbound hres
    have hcf' := callFrame_congr (σp := σp) hc hcf hlen hargs hko
    refine ⟨σ₃, .abstract (s := { s' with env := { s'.env with store := σp } }) hfp' habs hcf' hss
      hhav hht hgr hss₁ hnd hrd (hc.globalsBack' _ _ _ _) hrel' hup',
      fun y hy => hy.elim (hl y) fun hy => ?_, hn⟩
    by_cases hyl : y ∈ lhs
    · exact hl y hyl
    · rw [hn y hyl, hkeep y hy]; exact (HeapExplicit.updateStates_keep hup hyl).symm

end Group

/-! ## Runs of writes -/

/-- An expression that does not read `x` has the same value after a write of `x`. -/
theorem eval_update_fresh {f : Fac} {σ : Store} {x : Core.Expression.Ident} {v : SemValue}
    {e : Core.Expression.Expr} (he : ∀ y ∈ HasFvars.getFvars (P := Core.Expression) e, y ≠ x) :
    Core.Expression.eval f (σ.update x v) e = Core.Expression.eval f σ e :=
  LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun y ty hy => by
    have hy' : y ∈ HasFvars.getFvars (P := Core.Expression) e := by
      simp only [HasFvars.getFvars]
      rw [getVars_eq_freeVars_idents]
      exact List.mem_map.2 ⟨_, hy, rfl⟩
    simp [SemanticStore.update, he y hy']

/-- **Writes of distinct names run.** Writes `x := e` of distinct names, none of whose expressions
reads a name an earlier one writes, none of whose expressions reads a location unless `$heap` is
bound, each of a value of the type of the value its name holds that
every base command writes safely (`WriteSafe`), run without events and write each name the value
of its expression; the other names keep their values. -/
theorem sets_run {Γ₀ : UnorderedProgram} {f : Fac} (hSF : Γ₀.stateFunctions = [])
    (hvar : WellFormedSemanticEvalVar (P := Core.Expression) f) (md : MD) :
    ∀ (L : List (Core.Expression.Ident × Expr)) (s : CState), s.env.factory = f →
      (L.map Prod.fst).Nodup →
      L.Pairwise (fun xe xe' =>
        ∀ y ∈ HasFvars.getFvars (P := Core.Expression) (eraseExpr Γ₀ xe'.2), y ≠ xe.1) →
      ((∀ xe ∈ L, xe.2.hasRead .current Γ₀.sfReads = false) ∨ s.env.store heapIdent ≠ none) →
      (∀ xe ∈ L, ∃ v, Core.Expression.eval f s.env.store (eraseExpr Γ₀ xe.2) = some v ∧
        HasVal.valueOfStoredTy (P := Core.Expression) f s.env.store xe.1 v ∧
          WriteSafe f s.heap v) →
      ∃ σ'', RunsNormally Γ₀ s (L.map fun xe => .cmd (.set (.var xe.1) (.det xe.2) md))
          { s with env := { s.env with store := σ'' } } [] ∧
        (∀ y, y ∉ L.map Prod.fst → σ'' y = s.env.store y) ∧
        ∀ xe ∈ L, σ'' xe.1 = Core.Expression.eval f s.env.store (eraseExpr Γ₀ xe.2)
  | [], s, _, _, _, _, _ => ⟨s.env.store, .nil, fun _ _ => rfl, nofun⟩
  | (x, e) :: L, s, hf, hnd, hfv, hrd, hval => by
    obtain ⟨v, hv, hst, hsafe⟩ := hval (x, e) (.head _)
    obtain ⟨w, _, hw, -⟩ := id hst
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hfv
    have hstep : EvalIRCmd Γ₀ s (.cmd (.set (.var x) (.det e) md))
        { s with env := { s.env with store := s.env.store.update x v } } [] := by
      refine .baseState (evs := []) (evalCState_iff.2 ⟨_, ?_, rfl⟩) (fun z u hz hzn => ?_) rfl
        (NoLocWrite.setVar _ _ _) ?_
      · subst hf
        exact .eval_set hv (updateState_update v hw) hst hvar
      · by_cases hzx : z = x
        · subst hzx
          simp only [SemanticStore.update, ↓reduceIte, Option.some.injEq] at hz
          subst hz
          exact hf ▸ hsafe
        · simp only [SemanticStore.update, hzx, ↓reduceIte] at hz
          exact absurd hz hzn
      · rcases hrd with h | h
        · exact .inl (by
            simpa [cmdHasRead, rhsHasRead] using h (x, e) (.head _))
        · exact .inr h
    have hfresh : ∀ xe ∈ L, Core.Expression.eval f (s.env.store.update x v) (eraseExpr Γ₀ xe.2) =
        Core.Expression.eval f s.env.store (eraseExpr Γ₀ xe.2) := fun xe hxe =>
      eval_update_fresh (hfv.1 xe hxe)
    have hne : ∀ xe ∈ L, xe.1 ≠ x := fun xe hxe he => hnd.1 (he ▸ List.mem_map_of_mem hxe)
    obtain ⟨σ'', hr, hk, hw'⟩ := sets_run hSF hvar md L
      { s with env := { s.env with store := s.env.store.update x v } } hf hnd.2 hfv.2
      (hrd.imp (fun h xe hxe => h xe (.tail _ hxe)) fun h => by
        by_cases hxh : x = heapIdent
        · simp [SemanticStore.update, hxh]
        · simpa [SemanticStore.update, Ne.symm hxh] using h)
      (fun xe hxe => by
        obtain ⟨v', hv', hst', hs'⟩ := hval xe (.tail _ hxe)
        refine ⟨v', (hfresh xe hxe).trans hv', storedTy_at hst' ?_, hs'⟩
        simp [SemanticStore.update, hne xe hxe])
    refine ⟨σ'', RunsNormally.cons hstep rfl hr, fun y hy => ?_, fun xe hxe => ?_⟩
    · have hyx : y ≠ x := fun h => hy (h ▸ .head _)
      rw [hk y fun hm => hy (.tail _ hm)]
      simp [SemanticStore.update, hyx]
    · rcases List.mem_cons.1 hxe with rfl | hxe
      · rw [hk _ hnd.1, hv]
        simp [SemanticStore.update]
      · exact (hw' xe hxe).trans (hfresh xe hxe)

end -- public section

end Cortex.InoutArgs
