/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.WF
public import Strata.Languages.Core.ProcedureType
public import Strata.Util.ExceptProps
import Strata.Util.ListUtilsProps
import Strata.DL.Imperative.MetaDataProps
import Strata.Util.HMapsProps
import Strata.Util.ListMapProps
import all Strata.DL.Imperative.CFG
import all Strata.Languages.Core.ProcedureType
import Strata.Languages.Core.IdentifiersProps
import Strata.Util.Tactics
public import Strata.Languages.Core.CmdType
public import Strata.Languages.Core.StatementType
import Strata.Languages.Core.Typing.Props.CmdTypeProps
import all Strata.Languages.Core.StatementType
import all Strata.Languages.Core.TypeSkolem
import Strata.Languages.Core.Typing.Props.TypeSkolemProps
public import Strata.Languages.Core.ProcedureProps
public import Strata.DL.Imperative.CFGProps
import all Strata.Languages.Core.ProcedureProps
import all Strata.Languages.Core.Procedure
import all Strata.DL.Lambda.LExprTypeEnv
import all Strata.DL.Lambda.LExprTypeSpec
import all Strata.Languages.Core.CmdType
import Strata.Languages.Core.StatementProps
import Strata.DL.Lambda.LExprEvalFuelProps

/-! # Well-formedness established by the CFG type checker

`CFG.typeCheck_establishes_wfcfg`: a successful `CFG.typeCheck` run establishes
`WF.WFCFGProp`. Each conjunct inverts one of the guards that run before the
per-block loop: the three structural conjuncts invert `checkUniqueLabels`,
`checkEntryExists` and `checkTargetLabels`; the scoping conjuncts invert
`checkBlockInitsNodup`, `checkDomScoped`, `checkInitsIncomparable` and
`checkNoLoopInits`.

The scoping conjuncts are stated over the same graph analyses the guards compute
(`computeDominators`, `cycleLabelsWith`, `reachableLabels`), so this theorem
holds whatever those analyses return. `cycleLabelsWith_correct`
(`Strata.DL.Imperative.CFGCyclesProps`) proves that `cycleLabelsWith succs labels`
computes the nodes on a cycle among those the search from `labels` reaches
(every block, since the type checker passes `cfg.labels`), and
`Strata.DL.Imperative.CFGReachProps` relates `reachableLabels` to paths when the
labels are distinct; `computeDominators_correct`
(`Strata.DL.Imperative.CFGDominatorsCorrect`) proves that `computeDominators`
computes path-based dominance on the reachable labels when the labels are
distinct and include the entry.

`Procedure.InitsNotReachableSound`, `Procedure.InitsNotReachableCorrect` (propositions, proved for
every input in `InitsNotReachableProps.lean`): when `initsNotReachableB` accepts, no declaring
block reaches another one that declares the same local.

Renaming a procedure's reserved type parameters and skolemizing its body keep the variables a CFG
body reads, writes and declares.

`Procedure.typeCheckIn_inputsNodup`: a procedure that passes `Procedure.typeCheckIn` has
distinct input names; `Procedure.typeCheckIn_oldNamesFresh`: it satisfies
`Procedure.Header.oldNamesFresh`, since none of its parameters is named `old x`
(`Procedure.typeCheck_ioNotOld`). The `Procedure.typeCheck` forms of the latter two follow.
-/

public section

namespace Core
namespace Procedure

open Imperative.CFG (cycleLabelsWith)
open Imperative.CFG.Dom (dominates)
open Strata (FileRange)

/-- A successful `checkUniqueLabels` run means the CFG's block labels are all
distinct. -/
private theorem checkUniqueLabels_sound
    {procName : CoreIdent} {cfg : DetCFG} {sourceLoc : FileRange}
    (h : checkUniqueLabels procName cfg sourceLoc = .ok ()) :
    cfg.labels.Nodup := by
  unfold checkUniqueLabels at h
  have hc := (Except.ite_error_then_eq_ok.mp h).1
  exact List.nodup_of_nodupB (by simpa using hc)

/-- A successful `checkEntryExists` run means the entry label names an existing
block. -/
private theorem checkEntryExists_sound {procName : CoreIdent} {cfg : DetCFG} {sourceLoc : FileRange}
    (h : checkEntryExists procName cfg sourceLoc = .ok ()) :
    cfg.entry ∈ cfg.labels := by
  unfold checkEntryExists at h
  have hc := (Except.ite_error_then_eq_ok.mp h).1
  exact List.mem_of_elem_eq_true (by simpa using hc)

/-- A successful `checkTargetLabels` run means every transfer target names an
existing block. -/
private theorem checkTargetLabels_sound
    {procName : CoreIdent} {cfg : DetCFG} {sourceLoc : FileRange}
    (h : checkTargetLabels procName cfg sourceLoc = .ok ()) :
    ∀ lbl blk, (lbl, blk) ∈ cfg.blocks →
      ∀ t ∈ blk.transfer.targets, t ∈ cfg.labels := by
  unfold checkTargetLabels at h
  simp only at h
  obtain ⟨⟨⟩, h, -⟩ := (Except.bind_is_ok _ _ _).mp h
  -- Each loop body only yields or fails, so the success of the outer loop gives
  -- the success of each block's inner loop, and that gives each target's check.
  have hblocks := List.forIn_yield_ok_mem cfg.blocks _ _ ?hne h
  case hne =>
    intro x _ hx
    simp only [bind, Except.bind] at hx
    split at hx <;> simp_all [pure, Except.pure]
  intro lbl blk hmem t ht
  have hblk := hblocks (lbl, blk) hmem
  simp only [bind, Except.bind] at hblk
  split at hblk
  · simp at hblk
  · rename_i r hinner
    have htgts := List.forIn_yield_ok_mem blk.transfer.targets _ _ ?hne2 hinner
    case hne2 =>
      intro y _ hy
      split at hy <;> simp_all [pure, Except.pure]
    have ht' := htgts t ht
    split at ht'
    · simp at ht'
    · rename_i hc
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hc
      rw [Std.HashSet.contains_ofList] at hc
      exact List.mem_of_elem_eq_true hc

/-- A local declared by a block's `init`s appears in `cfgInitDeclBlocks` paired
with that block's label. -/
private theorem mem_cfgInitDeclBlocks_of_blockInitVars
    {cfg : DetCFG} {lbl : String} {blk : Imperative.BasicBlock String Command Expression}
    {x : Expression.Ident}
    (hmem : (lbl, blk) ∈ cfg.blocks) (hx : x ∈ WF.blockInitVars blk) :
    (x, lbl) ∈ cfgInitDeclBlocks cfg :=
  List.mem_flatMap.mpr ⟨(lbl, blk), hmem, List.mem_map.mpr ⟨x, hx, rfl⟩⟩

/-- An entry `(x, lbl)` in `cfgInitDeclBlocks cfg` comes from a block labelled
`lbl` that declares `x`. -/
private theorem blockInitVars_of_mem_cfgInitDeclBlocks
    {cfg : DetCFG} {x : Expression.Ident} {lbl : String}
    (h : (x, lbl) ∈ cfgInitDeclBlocks cfg) :
    ∃ blk, (lbl, blk) ∈ cfg.blocks ∧ x ∈ WF.blockInitVars blk := by
  obtain ⟨⟨l, blk⟩, hmem, hx⟩ := List.mem_flatMap.mp h
  obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hx
  simp only [Prod.mk.injEq] at hyx
  obtain ⟨rfl, rfl⟩ := hyx
  exact ⟨blk, hmem, hy⟩

/-- A graph's declared locals and their declaring blocks are kept by a map that keeps the
    variables each command defines. -/
theorem cfgInitDeclBlocks_mapCmdsGuards (cfg : DetCFG) (fc : Command → Command)
    (fe : Expression.Expr → Expression.Expr)
    (h : ∀ c, Command.definedVars (fc c) = Command.definedVars c) :
    cfgInitDeclBlocks (DetCFG.mapCmdsGuards cfg fc fe) =
      cfgInitDeclBlocks cfg := by
  simp only [cfgInitDeclBlocks, DetCFG.mapCmdsGuards, WF.blockInitVars,
    List.flatMap_map, h]

/-- A successful `checkBlockInitsNodup` run means no block declares the same
local more than once. -/
private theorem checkBlockInitsNodup_sound
    {procName : CoreIdent} {cfg : DetCFG} {sourceLoc : FileRange}
    (h : checkBlockInitsNodup procName cfg sourceLoc = .ok ()) :
    ∀ lbl blk, (lbl, blk) ∈ cfg.blocks → (WF.blockInitVars blk).Nodup := by
  unfold checkBlockInitsNodup at h
  have hb := (Except.ite_error_else_eq_ok.mp h).1
  simp only [blockInitsNodupB, List.all_eq_true] at hb
  intro lbl blk hmem
  exact List.nodup_of_nodupB (hb (lbl, blk) hmem)

/-- A successful `checkDomScoped` run means every CFG-local that a *reachable*
block reads or assigns is declared in a block that dominates it. -/
private theorem checkDomScoped_sound {procName : CoreIdent} {cfg : DetCFG} {sourceLoc : FileRange}
    (h : checkDomScoped cfg.computeDominators cfg.reachableLabels
      procName cfg sourceLoc = .ok ()) :
    ∀ Blbl Bblk, (Blbl, Bblk) ∈ cfg.blocks →
      cfg.isReachable Blbl = true →
      ∀ x ∈ WF.blockReadVars Bblk ++ WF.blockSetTargets Bblk,
        x ∈ WF.cfgInitVars cfg →
          ∃ Dlbl Dblk, (Dlbl, Dblk) ∈ cfg.blocks ∧ x ∈ WF.blockInitVars Dblk ∧
            dominates cfg.computeDominators Dlbl Blbl = true := by
  unfold checkDomScoped at h
  have hb := (Except.ite_error_else_eq_ok.mp h).1
  simp only [domScopedB, List.all_eq_true] at hb
  intro Blbl Bblk hmem hreach x hx hinit
  -- `hreach` discharges the "unreachable blocks are vacuously fine" disjunct,
  -- leaving the per-local scoping fact for this block.
  rw [Imperative.CFG.isReachable] at hreach
  have hbb := hb (Blbl, Bblk) hmem
  rw [hreach, Bool.not_true, Bool.false_or] at hbb
  rw [List.all_eq_true] at hbb
  have hbx := hbb x hx
  rw [Bool.or_eq_true] at hbx
  rcases hbx with hne | hany
  · rw [Bool.not_eq_true', Std.HashSet.contains_ofList, List.contains_eq_mem,
      decide_eq_false_iff_not] at hne
    exact absurd hinit hne
  · simp only [List.any_eq_true] at hany
    obtain ⟨d, hd_mem, hddom⟩ := hany
    obtain ⟨Dblk, hDmem, hDinit⟩ :=
      blockInitVars_of_mem_cfgInitDeclBlocks (List.of_mem_groupValuesByKey hd_mem)
    exact ⟨d, Dblk, hDmem, hDinit, hddom⟩

/-- A successful `checkInitsIncomparable` run means any two distinct *reachable*
blocks that declare the same local do not dominate each other. -/
private theorem checkInitsIncomparable_sound
    {procName : CoreIdent} {cfg : DetCFG} {sourceLoc : FileRange}
    (h : checkInitsIncomparable cfg.computeDominators cfg.reachableLabels
      procName cfg sourceLoc = .ok ()) :
    ∀ D1 D2 B1 B2, (D1, B1) ∈ cfg.blocks → (D2, B2) ∈ cfg.blocks →
      cfg.isReachable D1 = true → cfg.isReachable D2 = true →
      D1 ≠ D2 → ∀ x, x ∈ WF.blockInitVars B1 → x ∈ WF.blockInitVars B2 →
        dominates cfg.computeDominators D1 D2 = false ∧
        dominates cfg.computeDominators D2 D1 = false := by
  unfold checkInitsIncomparable at h
  have hb := (Except.ite_error_else_eq_ok.mp h).1
  simp only [initsIncomparableB, List.all_eq_true] at hb
  intro D1 D2 B1 B2 hm1 hm2 hc1 hc2 hne x hx1 hx2
  have hp1 := mem_cfgInitDeclBlocks_of_blockInitVars hm1 hx1
  have hp2 := mem_cfgInitDeclBlocks_of_blockInitVars hm2 hx2
  have hg1 := List.mem_groupValuesByKey (keep := cfg.reachableLabels.contains) hp1 hc1
  have hg2 := List.mem_groupValuesByKey (keep := cfg.reachableLabels.contains) hp2 hc2
  -- The guard at declarer `(x, D2)` rules out `D1` dominating `D2`, and the
  -- guard at `(x, D1)` rules out `D2` dominating `D1`.
  have h12 := hb (x, D2) hp2
  have h21 := hb (x, D1) hp1
  simp only [Imperative.CFG.isReachable] at hc1 hc2
  simp only [hc1, hc2, Bool.not_true, Bool.false_or, List.all_eq_true] at h12 h21
  have hne' : D2 ≠ D1 := fun h => hne h.symm
  have a := h12 D1 hg1
  have b := h21 D2 hg2
  simp only [Bool.or_eq_true, beq_iff_eq, hne, hne', false_or,
    Bool.not_eq_true'] at a b
  exact ⟨a, b⟩

/-- A successful `checkNoLoopInits` run means no *reachable* block that declares
a local lies on a cycle. -/
private theorem checkNoLoopInits_sound
    {procName : CoreIdent} {cfg : DetCFG} {sourceLoc : FileRange}
    (h : checkNoLoopInits procName cfg.reachableLabels
      (cycleLabelsWith cfg.succMap cfg.labels) cfg sourceLoc = .ok ()) :
    ∀ lbl blk, (lbl, blk) ∈ cfg.blocks → cfg.isReachable lbl = true →
      WF.blockInitVars blk ≠ [] →
        (cycleLabelsWith cfg.succMap cfg.labels).contains lbl = false := by
  unfold checkNoLoopInits at h
  have hb := (Except.ite_error_else_eq_ok.mp h).1
  simp only [noLoopInitsB, List.all_eq_true] at hb
  intro lbl blk hmem hr hne
  have hl := hb (lbl, blk) hmem
  simp only [Imperative.CFG.isReachable] at hr
  have hemp : (WF.blockInitVars blk).isEmpty = false := by
    cases hv : WF.blockInitVars blk with
    | nil => exact absurd hv hne
    | cons _ _ => rfl
  simp only [hemp, hr, Bool.true_and, Bool.false_or, Bool.not_eq_true'] at hl
  exact hl

/-- When `initsNotReachableB` accepts, no reachable block that declares a local reaches, in one or
more steps, another reachable block that declares the same local. `ds` pairs each local with a
block that declares it. `initsNotReachableSound_holds` (`InitsNotReachableProps.lean`) proves it for
every input. -/
@[expose] def InitsNotReachableSound (ds : List (Expression.Ident × String))
    (reachable : Std.HashSet String) (succs : Std.HashMap String (List String)) : Prop :=
  initsNotReachableB ds reachable succs = true →
    ∀ x d1 d2, (x, d1) ∈ ds → (x, d2) ∈ ds → reachable.contains d1 = true →
      reachable.contains d2 = true → d1 ≠ d2 →
        ∀ v, Imperative.CFG.Edge succs d1 v → ¬ Imperative.CFG.Reaches succs v d2

/-- `initsNotReachableB` is sound (`InitsNotReachableSound`) for every input. -/
@[expose] def InitsNotReachableCorrect : Prop :=
  ∀ ds reachable succs, InitsNotReachableSound ds reachable succs

/-- No parameter of a procedure that passes `checkParamNames` is named `old x`. -/
private theorem checkParamNames_ioNotOld {proc : Procedure} {sourceLoc : FileRange} {u : Unit}
    (h : checkParamNames proc sourceLoc = .ok u) :
    ∀ id ∈ proc.header.inputs.keys ++ proc.header.outputs.keys,
      ∀ x, id ≠ CoreIdent.mkOld x := by
  intro id hid x heq
  unfold checkParamNames at h
  split at h
  · contradiction
  · rename_i hnone
    have hnot := List.find?_eq_none.mp hnone id hid
    exact hnot ((isOldIdent_iff_exists_mkOld id).2 ⟨x, heq⟩)

/-- Renaming a procedure's reserved type parameters keeps its parameter names. -/
theorem renameReservedTypeArgs_keys (avoid : Unit → List String)
    (proc : Procedure) (annot : Unit → List Lambda.LMonoTy) :
    (proc.renameReservedTypeArgs avoid annot).header.inputs.keys = proc.header.inputs.keys ∧
      (proc.renameReservedTypeArgs avoid annot).header.outputs.keys =
        proc.header.outputs.keys := by
  unfold Procedure.renameReservedTypeArgs
  rcases renameReservedWith_cases proc.header.typeArgs
      (fun u => proc.mentionedTyVarsIn (annot u) ++ avoid u) proc.renameTypeArgs proc with
    ⟨heq, -⟩ | heq
  · rw [heq]
    exact ⟨rfl, rfl⟩
  · rw [heq]
    exact (Procedure.renameTypeArgs_names proc _).2

/-- A procedure that passes the checker proper (`typeCheckCore`) has distinct input names. -/
theorem typeCheckCore_inputsNodup
    (h : typeCheckCore scope progSigs C Env p proc md tyNames = .ok r) :
    proc.header.inputs.keys.Nodup := by
  unfold typeCheckCore at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  elim_err h with hnd
  simpa using hnd

/-- No parameter of a procedure that passes the checker proper (`typeCheckCore`) is named
    `old x`. -/
theorem typeCheckCore_ioNotOld
    (h : typeCheckCore scope progSigs C Env p proc md tyNames = .ok r) :
    ∀ id ∈ proc.header.inputs.keys ++ proc.header.outputs.keys,
      ∀ x, id ≠ CoreIdent.mkOld x := by
  unfold typeCheckCore at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  elim_err h
  elim_err h
  elim_err h with _ hold
  exact checkParamNames_ioNotOld hold

/-- No parameter of a procedure that passes the checker proper (`typeCheckCore`) is the `old`
    name of an input or in-out parameter. -/
theorem typeCheckCore_oldNamesFresh
    (h : typeCheckCore scope progSigs C Env p proc md tyNames = .ok r) :
    proc.header.oldNamesFresh :=
  fun g _ hm => typeCheckCore_ioNotOld h _ hm g.name rfl

/-- A procedure `typeCheckIn` accepts passes the checker proper (`typeCheckCore`) after its
    reserved type parameters are renamed, with rigid constants avoiding the type names the
    procedure mentions. -/
theorem typeCheckIn_core_ok (h : typeCheckIn scope progSigs C Env p proc md = .ok r) :
    typeCheckCore scope progSigs C Env p
      (proc.renameReservedTypeArgs (fun _ => Statement.substTyVars Env ++ scopeTyVars C Env)
        fun _ => procAnnotTys proc) md (fun _ => procTyNames proc (procAnnotTys proc)) =
      .ok r := by
  unfold typeCheckIn at h
  obtain ⟨_, -, hcore⟩ := (Except.bind_is_ok _ _ _).mp h
  exact hcore

/-- A procedure `typeCheck` accepts passes the checker proper (`typeCheckCore`) after its
    reserved type parameters are renamed, with rigid constants avoiding the type names in scope,
    those of the procedure signatures of `p` and those the procedure mentions. -/
theorem typeCheck_core_ok (h : typeCheck C Env p proc md = .ok r) :
    typeCheckCore (scopeTyNameThunk C Env)
      (procSigTyNameThunk p) C Env p
      (proc.renameReservedTypeArgs (fun _ => Statement.substTyVars Env ++ scopeTyVars C Env)
        fun _ => procAnnotTys proc) md (fun _ => procTyNames proc (procAnnotTys proc)) =
      .ok r :=
  typeCheckIn_core_ok h

/-- A procedure `typeCheckIn` accepts has distinct input names. -/
theorem typeCheckIn_inputsNodup (h : typeCheckIn scope progSigs C Env p proc md = .ok r) :
    proc.header.inputs.keys.Nodup := by
  rw [← (renameReservedTypeArgs_keys _ proc _).1]
  exact typeCheckCore_inputsNodup (typeCheckIn_core_ok h)

/-- No parameter of a procedure `typeCheckIn` accepts is named `old x`. -/
private theorem typeCheckIn_ioNotOld (h : typeCheckIn scope progSigs C Env p proc md = .ok r) :
    ∀ id ∈ proc.header.inputs.keys ++ proc.header.outputs.keys,
      ∀ x, id ≠ CoreIdent.mkOld x := by
  rw [← (renameReservedTypeArgs_keys _ proc _).1, ← (renameReservedTypeArgs_keys _ proc _).2]
  exact typeCheckCore_ioNotOld (typeCheckIn_core_ok h)

/-- No parameter of a procedure `typeCheckIn` accepts is the `old` name of an input or in-out
    parameter. -/
theorem typeCheckIn_oldNamesFresh (h : typeCheckIn scope progSigs C Env p proc md = .ok r) :
    proc.header.oldNamesFresh :=
  fun g _ hm => typeCheckIn_ioNotOld h _ hm g.name rfl

/-- No parameter of a procedure that passes type checking is named `old x`. -/
theorem typeCheck_ioNotOld
    (h : typeCheck C Env p proc md = .ok r) :
    ∀ id ∈ proc.header.inputs.keys ++ proc.header.outputs.keys,
      ∀ x, id ≠ CoreIdent.mkOld x :=
  typeCheckIn_ioNotOld h

/-- No parameter of a procedure that passes type checking is the `old` name of an input or
    in-out parameter. -/
theorem typeCheck_oldNamesFresh
    (h : typeCheck C Env p proc md = .ok r) : proc.header.oldNamesFresh :=
  typeCheckIn_oldNamesFresh h

end Procedure

/-! ### The variables the command checker finds in scope -/

section
open Lambda Imperative

/-- Contexts that agree on every lookup know the same variables. -/
private theorem knownVars_iff_of_findEq {Γ Γ' : Lambda.TContext Unit}
    (h : Lambda.TContext.FindEq (T := CoreLParams) Γ' Γ) (x : CoreIdent) :
    x ∈ Γ'.knownVars ↔ x ∈ Γ.knownVars := by
  unfold Lambda.TContext.knownVars
  unfold Lambda.TContext.FindEq at h
  obtain ⟨hf, -⟩ := h
  rw [Strata.Util.HMaps.mem_keys_iff_find?, Strata.Util.HMaps.mem_keys_iff_find?, hf x]

/-- Every free variable of an expression the resolver accepts is bound in its context. -/
private theorem SourceExpr.resolve_getFvars_known {C : Expression.TyContext}
    {E E' : Expression.TyEnv} {e : Expression.Expr} {et : LExprT CoreLParams.mono}
    (h : SourceExpr.resolve C E e = .ok (et, E')) :
    ∀ x ∈ HasFvars.getFvars e, x ∈ E.context.knownVars := by
  intro x hx
  have hx' : x ∈ (LExpr.freeVars e).map Prod.fst := by
    rw [← Core.getVars_core_eq]
    exact hx
  obtain ⟨⟨y, ann⟩, hmem, rfl⟩ := List.mem_map.mp hx'
  exact SourceExpr.resolve_WellScoped C E E' e et h _ hmem

/-- Every free variable of the expressions the resolver accepts in a row is bound in the
    context it starts from. -/
private theorem SourceExpr.resolves_getFvars_known {C : Expression.TyContext} :
    ∀ {E E' : Expression.TyEnv} {es : List Expression.Expr}
      {ets : List (LExprT CoreLParams.mono)},
    SourceExpr.resolves C E es = .ok (ets, E') →
      ∀ e ∈ es, ∀ x ∈ HasFvars.getFvars e, x ∈ E.context.knownVars
  | _, _, [], _, _ => fun e he => absurd he List.not_mem_nil
  | E, E', e₀ :: es, ets, h => by
    obtain ⟨t, E₁, ts, hres, hrest, -⟩ := SourceExpr.resolves_cons_inv h
    intro e he x hx
    rcases List.mem_cons.mp he with rfl | he
    · exact SourceExpr.resolve_getFvars_known hres x hx
    · exact (knownVars_iff_of_findEq (SourceExpr.resolve_context_FindEq C E E₁ e₀ t hres) x).mp
        (SourceExpr.resolves_getFvars_known hrest e he x hx)

/-- Resolving expressions in a row keeps every lookup of the context. -/
private theorem resolves_knownVars {C : Expression.TyContext} {E E' : Expression.TyEnv}
    {es : List Expression.Expr} {ets : List (LExprT CoreLParams.mono)}
    (h : SourceExpr.resolves C E es = .ok (ets, E')) :
    ∀ x ∈ E'.context.knownVars, x ∈ E.context.knownVars :=
  (SourceExpr.resolves_preserves C (fun E₁ => ∀ x ∈ E₁.context.knownVars, x ∈ E.context.knownVars)
    (fun _ => True) (fun E₁ E₂ e et hr hI => ⟨fun x hx => hI x
      ((knownVars_iff_of_findEq (SourceExpr.resolve_context_FindEq C E₁ E₂ e et hr) x).mp hx),
      trivial⟩) E E' es ets h (fun _ hx => hx)).1

/-- Every variable a command reads is bound in the context the command checker checks it in. -/
private theorem Statement.typeCheckCmd_readVars_known {C : LContext CoreLParams} {E E' : TEnv Unit}
    {P : Program} {c c' : Command} (h : Statement.typeCheckCmd C E P c = .ok (c', E')) :
    ∀ x ∈ HasVarsImp.readVars (P := Expression) c, x ∈ E.context.knownVars := by
  cases Statement.typeCheckCmd_ok_inv h with
  | cmd run =>
    cases run with
    | initDet _ _ hpre hinfer =>
      obtain ⟨-, -, -, -, rfl, -⟩ := CmdType.preprocess_inv C E _ _ _ hpre
      obtain ⟨ea, hres, -⟩ := CmdType.inferType_inv C _ _ _ _ _ _ hinfer
      exact SourceExpr.resolve_getFvars_known hres
    | setDet _ hinfer =>
      obtain ⟨ea, hres, -⟩ := CmdType.inferType_inv C _ _ _ _ _ _ hinfer
      exact SourceExpr.resolve_getFvars_known hres
    | assert hinfer | check hinfer | assume hinfer | cover hinfer =>
      obtain ⟨ea, hres, -⟩ := CmdType.inferType_inv C _ _ _ _ _ _ hinfer
      exact SourceExpr.resolve_getFvars_known hres
    | initNondet | setNondet =>
      intro x hx
      simp [HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars, ExprOrNondet.getVars] at hx
  | call _ _ _ hlhs hsig hres =>
    have hg := (Identifier.instantiateAndSubsts_genOnly _ C E _ _ hlhs).trans
      (LMonoTySignature.instantiate_genOnly C _ _ _ _ _ hsig)
    intro x hx
    obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp hx
    have hk := SourceExpr.resolves_getFvars_known hres e he x hxe
    rwa [hg.context] at hk

/-- The command checker adds to the context only the variable a command declares. -/
private theorem Statement.typeCheckCmd_knownVars {C : LContext CoreLParams} {E E' : TEnv Unit}
    {P : Program} {c c' : Command} (h : Statement.typeCheckCmd C E P c = .ok (c', E')) :
    ∀ x ∈ E'.context.knownVars,
      x ∈ E.context.knownVars ∨ x ∈ HasVarsImp.definedVars (P := Expression) c false := by
  have hres : ∀ {E₁ E₂ : TEnv Unit} {e : Expression.Expr} {et : LExprT CoreLParams.mono},
      SourceExpr.resolve C E₁ e = .ok (et, E₂) → ∀ x,
        x ∈ E₂.context.knownVars → x ∈ E₁.context.knownVars :=
    fun h x => (knownVars_iff_of_findEq (SourceExpr.resolve_context_FindEq C _ _ _ _ h) x).mp
  have hupd : ∀ {E₁ : TEnv Unit} {y : CoreIdent} {ty : LTy} {x : CoreIdent},
      x ∈ (CmdType.update E₁ y ty).context.knownVars → x = y ∨ x ∈ E₁.context.knownVars := by
    intro E₁ y ty x hx
    simp only [CmdType.update, TEnv.addInNewestContext, TEnv.updateContext, TEnv.context,
      TContext.knownVars] at hx ⊢
    rcases Strata.Util.HMaps.mem_keys_addInNewest hx with hx | hx
    · have := Strata.Util.HMap.mem_keys_ofList _ _ hx
      exact .inl (by simpa using this)
    · exact .inr hx
  cases Statement.typeCheckCmd_ok_inv h with
  | cmd run =>
    cases run with
    | initDet _ _ hpre hinfer hunify hpost =>
      obtain ⟨m0, mtyP, -, rfl, rfl, -⟩ := CmdType.preprocess_inv C E _ _ _ hpre
      obtain ⟨ea, hr, -⟩ := CmdType.inferType_inv C _ _ _ _ _ _ hinfer
      obtain ⟨a, b, Sx, -, -, -, rfl⟩ := CmdType.unifyTypes_inv _ _ _ _ hunify
      obtain ⟨-, rfl⟩ := CmdType.postprocess_inv _ _ _ _ _ hpost
      intro x hx
      rcases hupd hx with rfl | hx
      · exact .inr (by simp [HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars])
      · exact .inl (hres hr x hx)
    | initNondet _ hpre hpost =>
      obtain ⟨m0, mtyP, -, rfl, rfl, -⟩ := CmdType.preprocess_inv C E _ _ _ hpre
      obtain ⟨-, rfl⟩ := CmdType.postprocess_inv _ _ _ _ _ hpost
      intro x hx
      rcases hupd hx with rfl | hx
      · exact .inr (by simp [HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars])
      · exact .inl hx
    | setDet _ hinfer hunify =>
      obtain ⟨ea, hr, -⟩ := CmdType.inferType_inv C _ _ _ _ _ _ hinfer
      obtain ⟨a, b, Sx, -, -, -, rfl⟩ := CmdType.unifyTypes_inv _ _ _ _ hunify
      exact fun x hx => .inl (hres hr x hx)
    | setNondet => exact fun x hx => .inl hx
    | assert hinfer | check hinfer | assume hinfer | cover hinfer =>
      obtain ⟨ea, hr, -⟩ := CmdType.inferType_inv C _ _ _ _ _ _ hinfer
      exact fun x hx => .inl (hres hr x hx)
  | call _ _ _ hlhs hsig hr =>
    have hg := (Identifier.instantiateAndSubsts_genOnly _ C E _ _ hlhs).trans
      (LMonoTySignature.instantiate_genOnly C _ _ _ _ _ hsig)
    intro x hx
    left
    rw [← hg.context]
    exact resolves_knownVars hr x hx

/-- Skolemizing an expression's type annotations keeps its free variables. -/
theorem getFvars_skolemizeBody (nm : Option String) (σ : RigidNames) (e : Expression.Expr) :
    HasFvars.getFvars (skolemizeBody nm σ e) = HasFvars.getFvars e :=
  Lambda.getVars_replaceUserProvidedType_opAnnot e _ _

/-- Mapping expressions that keep their free variables, and types, over a command keeps the
    variables it reads. -/
private theorem Command.readVars_mapCmdWith {fe : Expression.Expr → Expression.Expr}
    (ft : LMonoTy → LMonoTy) (hfe : ∀ e, HasFvars.getFvars (fe e) = HasFvars.getFvars e)
    (c : Command) :
    HasVarsImp.readVars (P := Expression) (mapCmdWith fe ft c) =
      HasVarsImp.readVars (P := Expression) c := by
  cases c with
  | cmd cc =>
    cases cc with
    | init x ty e md =>
      cases e <;> simp [mapCmdWith, HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars,
        ExprOrNondet.getVars, ExprOrNondet.map, hfe]
    | set x e md =>
      cases e <;> simp [mapCmdWith, HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars,
        ExprOrNondet.getVars, ExprOrNondet.map, hfe]
    | assert | check | assume | cover =>
      simp [mapCmdWith, HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars, hfe]
  | call pname tyArgs args md =>
    simp only [mapCmdWith, HasVarsImp.readVars, CmdExt.readVars]
    induction args with
    | nil => rfl
    | cons a as ih =>
      cases a <;> simp_all [Calls.getInputExprs, CallArg.mapInput]

/-- Mapping expressions that keep their free variables, and types, over the commands and guards
    of a CFG keeps the variables it reads, modifies and declares. -/
theorem DetCFG.vars_mapCmdsGuards_mapCmdWith (c : DetCFG) {fe : Expression.Expr → Expression.Expr}
    (ft : LMonoTy → LMonoTy) (hfe : ∀ e, HasFvars.getFvars (fe e) = HasFvars.getFvars e) :
    HasVarsImp.readVars (P := Expression) (DetCFG.mapCmdsGuards c (mapCmdWith fe ft) fe) =
        HasVarsImp.readVars (P := Expression) c ∧
      HasVarsImp.modifiedVars (P := Expression) (DetCFG.mapCmdsGuards c (mapCmdWith fe ft) fe) =
        HasVarsImp.modifiedVars (P := Expression) c ∧
      HasVarsImp.definedVars (P := Expression) (DetCFG.mapCmdsGuards c (mapCmdWith fe ft) fe)
          false = HasVarsImp.definedVars (P := Expression) c false := by
  obtain ⟨entry, blocks⟩ := c
  simp only [DetCFG.mapCmdsGuards, HasVarsImp.readVars, HasVarsImp.modifiedVars,
    HasVarsImp.definedVars, List.flatMap_map]
  have hr : ∀ x, HasVarsImp.readVars (P := Expression) (mapCmdWith fe ft x) =
      HasVarsImp.readVars (P := Expression) x := Command.readVars_mapCmdWith ft hfe
  have hm : ∀ x, HasVarsImp.modifiedVars (P := Expression) (mapCmdWith fe ft x) =
      HasVarsImp.modifiedVars (P := Expression) x := Command.modifiedVars_mapCmdWith fe ft
  have hd : ∀ x, HasVarsImp.definedVars (P := Expression) (mapCmdWith fe ft x) false =
      HasVarsImp.definedVars (P := Expression) x false := Command.definedVars_mapCmdWith fe ft
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> funext lb <;> obtain ⟨l, ⟨cmds, tr, md⟩⟩ := lb
  · simp only [HasVarsImp.readVars] at hr
    cases tr <;> simp only [hr, TransferCmd.mapGuard_condGoto, hfe, List.append_assoc,
      List.append_cancel_left_eq, TransferCmd.mapGuard_finish,
      TransferCmd.mapGuard_nondetGoto, List.append_nil] <;>
    · rw [MetaData.loopInvariantValues_mapExprs, List.flatMap_map]
      congr 1
      funext v
      cases v <;> simp [hfe]
  · simp only [HasVarsImp.modifiedVars] at hm
    simp [hm]
  · simp only [HasVarsImp.definedVars] at hd
    simp [hd]

/-- Renaming a procedure's reserved type parameters keeps the variables its CFG body reads,
    modifies and declares. -/
theorem Procedure.renameReservedTypeArgs_cfg (avoid : Unit → List String) (proc : Procedure)
    (annot : Unit → List Lambda.LMonoTy) {g : DetCFG} {o : Bool} (hb : proc.body = .cfg g o) :
    ∃ g', (proc.renameReservedTypeArgs avoid annot).body = .cfg g' o ∧
      HasVarsImp.readVars (P := Expression) g' = HasVarsImp.readVars (P := Expression) g ∧
      HasVarsImp.modifiedVars (P := Expression) g' = HasVarsImp.modifiedVars (P := Expression) g ∧
      HasVarsImp.definedVars (P := Expression) g' false =
        HasVarsImp.definedVars (P := Expression) g false := by
  unfold Procedure.renameReservedTypeArgs
  rcases renameReservedWith_cases proc.header.typeArgs
      (fun u => proc.mentionedTyVarsIn (annot u) ++ avoid u) proc.renameTypeArgs proc with
    ⟨heq, -⟩ | heq
  · rw [heq]
    exact ⟨g, hb, rfl, rfl, rfl⟩
  · rw [heq]
    simp only [Procedure.renameTypeArgs, Procedure.mapTys, hb]
    exact ⟨_, rfl, DetCFG.vars_mapCmdsGuards_mapCmdWith g _ (getFvars_mapExprTys _)⟩

/-- The body of an instance of a procedure modifies and declares the variables the procedure's
    body does. -/
theorem Procedure.instantiateTypes_body_vars {proc q : Procedure} {tys : List Expression.Ty}
    (h : proc.instantiateTypes tys = some q) :
    HasVarsImp.modifiedVars (P := Expression) q.body =
        HasVarsImp.modifiedVars (P := Expression) proc.body ∧
      HasVarsImp.definedVars (P := Expression) q.body false =
        HasVarsImp.definedVars (P := Expression) proc.body false := by
  unfold Procedure.instantiateTypes at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨ms, -, rfl⟩ := Option.map_eq_some_iff.1 h
  cases hb : proc.body with
  | structured ss o =>
    simp only [Procedure.mapTys, hb]
    exact ⟨Block.modifiedVars_mapExpr_mapCmdWith _ _ ss,
      Block.definedVars_mapExpr_mapCmdWith _ _ ss false⟩
  | cfg g o =>
    simp only [Procedure.mapTys, hb]
    exact (DetCFG.vars_mapCmdsGuards_mapCmdWith g _ (getFvars_mapExprTys _)).2
  | abstract => simp only [Procedure.mapTys, hb, and_self]

end

namespace CFG

open Procedure

/-- A CFG body accepted by `CFG.typeCheck` satisfies `WFCFGProp`: its block labels
are distinct, the entry and every branch target name existing blocks, and no
block declares a local twice. Moreover, with "dominates", "on a cycle" and
"reachable" meaning what `computeDominators`, `cycleLabelsWith` and
`reachableLabels` compute (`cycleLabelsWith_correct` and `CFGReachProps` relate
the last two to paths, here, where every block is a root and the labels are
distinct, and `computeDominators_correct` relates the first to paths on the
reachable blocks): every
local that some block declares and that a reachable block reads or assigns has
a declaring block that dominates it (possibly the same block, even if the use
comes first), two distinct reachable blocks declaring the same local do not
dominate each other, and no reachable declaring block is on a cycle. It makes
no claim about types, about name collisions with the header or globals, about
`checkInitsNotReachable`, or about unreachable blocks.

The property is stated for the input `cfg`, not for the annotated CFG that
`CFG.typeCheck` returns and `Procedure.typeCheck` stores as the procedure body, so by itself
it does not establish `WFProcedureProp.wfcfg` for the stored body. Carrying it
over needs a proof that type checking a command preserves the variables it
reads, assigns and declares, which no lemma provides yet for either body kind. -/
theorem typeCheck_establishes_wfcfg
    {C : Core.Expression.TyContext} {Env : Core.Expression.TyEnv}
    {P : Program} {proc : Procedure} {cfg : DetCFG} {sourceLoc : Strata.FileRange}
    {res : DetCFG × Core.Expression.TyEnv}
    (hrun : CFG.typeCheck C Env P proc cfg sourceLoc = .ok res) :
    WF.WFCFGProp P proc cfg := by
  unfold CFG.typeCheck at hrun
  obtain ⟨hu, hrun⟩ := Except.seq_guard_ok_iff.mp hrun
  obtain ⟨he, hrun⟩ := Except.seq_guard_ok_iff.mp hrun
  obtain ⟨ht, hrun⟩ := Except.seq_guard_ok_iff.mp hrun
  obtain ⟨hbn, hrun⟩ := Except.seq_guard_ok_iff.mp hrun
  obtain ⟨hic, hrun⟩ := Except.seq_guard_ok_iff.mp hrun
  obtain ⟨hds, hrun⟩ := Except.seq_guard_ok_iff.mp hrun
  obtain ⟨-, hrun⟩ := Except.seq_guard_ok_iff.mp hrun
  obtain ⟨hnl, -⟩ := Except.seq_guard_ok_iff.mp hrun
  exact ⟨checkUniqueLabels_sound hu, checkEntryExists_sound he,
    checkTargetLabels_sound ht,
    checkBlockInitsNodup_sound hbn, checkDomScoped_sound hds,
    checkInitsIncomparable_sound hic, checkNoLoopInits_sound hnl⟩

end CFG
end Core

end -- public section
