/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsBody
import Strata.Util.ListUtilsProps
import all Init.Data.String.TakeDrop
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitProps
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitSim
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitNew
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsProc
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsRel
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsStep
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsEvents
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCall
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsEntry
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCallSim
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsAbstract
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCmd
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsFrame
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsSteps
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsBody

/-! # The frames of the simulation

The facts the simulation of steps reads about a frame and its lowering (`FrameOK`) hold for a
body of a procedure of a program the pass accepts, in the frame of a call and in an entry frame.

## Key results

- `frameOK_of`, `lowered_temps_none`.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Cortex.Sem

public section

/-- A variable that an expression of a command reads is one the command uses, for an expression
without a time binder unless the command is a check. -/
theorem IRCmd.fvs_mem_usedVars {c : IRCmd} {e : Expr} (he : e ∈ c.exprs)
    (ho : ¬ IsCheck c → e.timePure = true) {x : Core.CoreIdent} (hx : x ∈ LocExpr.fvs e) :
    x ∈ c.usedVars := by
  by_cases hc : IsCheck c
  · match c, hc with
    | .cmd (.assert ..), _ | .cmd (.check ..), _ | .cmd (.assume ..), _ | .cmd (.cover ..), _ =>
      exact List.mem_flatMap.mpr ⟨e, he, hx⟩
  replace ho := ho hc
  unfold IRCmd.usedVars
  split <;> first
    | exact List.mem_flatMap.mpr ⟨e, he, hx⟩
    | exact List.mem_flatMap.mpr ⟨e, he, LocExpr.fvs_sub_hfvs e x ho hx⟩

/-- A command whose expressions may not read locations that are not variables uses the variables
its expressions' erasures read. -/
theorem IRCmd.usedVars_of_not_readsOK {c : IRCmd} (h : ¬ ReadsOK c) :
    c.usedVars = c.exprs.flatMap LocExpr.hfvs := by
  unfold IRCmd.usedVars
  split <;> first | rfl | exact absurd trivial h

/-- A variable that the erasure of an expression of such a command reads is one the command
uses. -/
theorem IRCmd.hfvs_mem_usedVars_of_not_readsOK {c : IRCmd} (h : ¬ ReadsOK c) {e : Expr}
    (he : e ∈ c.exprs) {x : Core.CoreIdent} (hx : x ∈ LocExpr.hfvs e) : x ∈ c.usedVars := by
  rw [IRCmd.usedVars_of_not_readsOK h]
  exact List.mem_flatMap.mpr ⟨e, he, hx⟩

/-- A variable a command assigns is one it writes outside a check (`compVars`). -/
theorem assigned_mem_compVars {c : IRCmd} {y : String} (hy : y ∈ assignedNames c) :
    ∃ x ∈ compVars c, x.name = y := by
  cases c with
  | cmd b =>
    cases b with
    | set l e md =>
      simp only [assignedNames, List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, by simp [compVars, IRCmd.updated, hx], rfl⟩
    | _ => simp_all [assignedNames, compVars, IRCmd.updated, IRCmd.declared]
  | call lhs _ _ _ | virtualCall lhs _ _ _ _ =>
    simp only [assignedNames, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, by simp [compVars, IRCmd.updated, hx], rfl⟩
  | _ => simp_all [assignedNames, compVars, IRCmd.updated, IRCmd.declared]

/-- A variable an expression of a command that may not read locations reads is one the command
reads outside a check (`compVars`). -/
theorem exprs_mem_compVars {c : IRCmd} (hr : ¬ ReadsOK c) {e : Expr} (he : e ∈ c.exprs)
    {x : Core.CoreIdent} (hx : x ∈ LocExpr.fvs e) : x ∈ compVars c := by
  cases c with
  | cmd b =>
    cases b with
    | set l _ _ => cases l <;> first | exact absurd trivial hr |
        simp only [compVars]; exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.2 ⟨e, he, hx⟩))
    | _ => exact absurd trivial hr
  | _ =>
    simp only [compVars]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨e, he, hx⟩))

/-- A body without a time binder outside its checks, whose names have no prefix `$heap` and whose
checks read only `stampName`s once erased, has commands and conditions that name none, and
handlers that bind none, when the calls of state-reading functions read the heap and names without
that prefix and are only in commands whose expressions may read locations. -/
theorem body_off {Γ : UnorderedProgram}
    (hsf : SfReadsOK Γ) {b : Body}
    (hcalls : (∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, ¬ ReadsOK c → ∀ e ∈ c.exprs,
      e.noCalls Γ.sfReads = true) ∧
      ∀ lb ∈ b.cfg.blocks, ∀ e ∈ lb.2.transfer.guards, e.noCalls Γ.sfReads = true)
    (h : ∀ x ∈ b.used ++ b.declared ++ b.handlers.map (·.binder), ¬ pfx.isPrefixOf x.name)
    (hst : ∀ x ∈ b.used, (stampVar? x.name).any pfx.isPrefixOf = false)
    (hcv : ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, ∀ x ∈ compVars c,
      Core.CoreIdent.oldStr.isPrefixOf x.name = false)
    (hold : ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, ¬ IsCheck c → ∀ e ∈ c.exprs, e.timePure = true)
    (hstn : ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, ∀ e ∈ c.exprs,
      ∀ x ∈ LocExpr.hfvs e .current Γ.sfReads, stampName x.name = true) :
    (∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, CmdOff Γ c) ∧
    (∀ lb ∈ b.cfg.blocks, ∀ e lt lf md, lb.2.transfer = .condGoto e lt lf md →
      ExprOffHeap (eraseExpr Γ e)) ∧
    ∀ hd ∈ b.handlers, ¬ pfx.isPrefixOf hd.binder.name := by
  have hu : ∀ x ∈ b.used, ¬ pfx.isPrefixOf x.name := fun x hx =>
    h x (List.mem_append_left _ (List.mem_append_left _ hx))
  have hd : ∀ x ∈ b.declared, ¬ pfx.isPrefixOf x.name := fun x hx =>
    h x (List.mem_append_left _ (List.mem_append_right _ hx))
  have husedVars : ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, ∀ x ∈ c.usedVars,
      ¬ pfx.isPrefixOf x.name := fun lb hlb c hc x hx =>
    hu x (List.mem_flatMap.mpr ⟨lb, hlb, List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨c, hc, List.mem_append_left _ hx⟩)⟩)
  have hstc : ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, ∀ e ∈ c.exprs, ∀ x ∈ LocExpr.fvs e,
      (stampVar? x.name).any pfx.isPrefixOf = false := fun lb hlb c hc e he x hx =>
    hst x (List.mem_flatMap.mpr ⟨lb, hlb, List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨c, hc, List.mem_append_left _
        (IRCmd.fvs_mem_usedVars he (fun h => hold lb hlb c hc h e he) hx)⟩)⟩)
  refine ⟨fun lb hlb c hc =>
      ⟨fun e he x hx =>
          husedVars lb hlb c hc x
            (IRCmd.fvs_mem_usedVars he (fun h => hold lb hlb c hc h e he) hx),
        fun hr e he => ?_, fun y hy => ?_, hold lb hlb c hc, hcalls.1 lb hlb c hc, hsf,
        fun l e md hce => hstc lb hlb c hc e
          (by rcases hce with rfl | rfl | rfl | rfl <;> simp [IRCmd.exprs]),
        fun y hy => by
          obtain ⟨x, hx, rfl⟩ := assigned_mem_compVars hy
          exact hcv lb hlb c hc x hx,
        fun hr e he x hx => hcv lb hlb c hc x (exprs_mem_compVars hr he hx),
        fun _ => hstc lb hlb c hc, fun _ => hstn lb hlb c hc⟩,
    fun lb hlb e lt lf md htr =>
      expr_off (hcalls.2 lb hlb e (by simp [htr, TransferCmd.guards])) fun x hx => hu x ?_,
    fun hd' hh => h _ (List.mem_append_right _ (List.mem_map_of_mem hh))⟩
  · cases hre : e.hasRead
    · rfl
    · exact absurd pfx_heapVar (husedVars lb hlb c hc heapIdent
        (IRCmd.hfvs_mem_usedVars_of_not_readsOK hr he
          (LocExpr.heapIdent_mem_hfvs_of_hasRead e hre
            (hold lb hlb c hc (fun h => hr h.readsOK) e he))))
  · have hmem : ∀ x : Core.Expression.Ident, x ∈ c.updated ∨ x ∈ c.declared →
        ¬ pfx.isPrefixOf x.name := by
      rintro x (hx | hx)
      · exact hu x (List.mem_flatMap.mpr ⟨lb, hlb, List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨c, hc, List.mem_append_right _ hx⟩)⟩)
      · exact hd x (List.mem_flatMap.mpr ⟨lb, hlb, List.mem_flatMap.mpr ⟨c, hc, hx⟩⟩)
    cases c with
    | cmd b =>
      cases b with
      | init x _ _ _ =>
        simp only [assignedNames, List.mem_singleton] at hy
        subst hy; exact hmem _ (.inr (List.mem_singleton_self _))
      | set l _ _ =>
        cases l with
        | var x =>
          simp only [assignedNames, Location.assigned, List.map_cons, List.map_nil,
            List.mem_singleton] at hy
          subst hy; exact hmem _ (.inl (List.mem_singleton_self _))
        | _ => simp [assignedNames, Location.assigned] at hy
      | _ => simp [assignedNames] at hy
    | call lhs _ _ _ | virtualCall lhs _ _ _ _ =>
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hmem x (.inl hx)
    | _ =>
      simp only [assignedNames, List.mem_singleton, List.not_mem_nil] at hy
      try (subst hy; exact hmem _ (.inl (List.mem_singleton_self _)))
  · exact List.mem_flatMap.mpr ⟨lb, hlb, List.mem_append_right _ (by rw [htr]; exact hx)⟩

/-- The temporaries have the prefix `$heap` and are not `$heap`. -/
theorem bodyTemps_pfx {Γ : UnorderedProgram} {b : Body} :
    ∀ p ∈ bodyTemps Γ b, pfx.isPrefixOf p.1 ∧ ident p.1 ≠ ident heapVar := by
  intro p hp
  rw [bodyTemps_cases hp]
  exact ⟨by simpa [pfx, lenVar] using pfx_isPrefixOf "$len",
    fun h => absurd (congrArg Identifier.name h) (by decide)⟩

/-- The erasure of a type in the context of a program is the program's. -/
theorem ctx_eraseTy (Γ : UnorderedProgram) : eraseTy (Program.unordered Γ).ctx = eraseTy Γ := by
  funext t; cases t; simp only [eraseTy, ctx_eraseMono]

/-- The procedures a virtual call may dispatch to read only the composites and the procedures. -/
theorem virtualTargets_congr {p q : UnorderedProgram} (hc : p.composites = q.composites)
    (hp : p.procedures = q.procedures) : p.virtualTargets = q.virtualTargets := by
  have hpar : p.parents = q.parents := by
    funext n; simp only [UnorderedProgram.parents, UnorderedProgram.findComposite?, hc]
  have hanc : p.ancestors = q.ancestors := by
    funext n
    simp only [UnorderedProgram.ancestors, hpar, hc]
    have hgo : ∀ k fr sn, UnorderedProgram.ancestors.go p k fr sn =
        UnorderedProgram.ancestors.go q k fr sn := by
      intro k
      induction k with
      | zero => intro fr sn; rfl
      | succ k ih => intro fr sn; cases fr <;> simp only [UnorderedProgram.ancestors.go, ih, hpar]
    rw [hgo]
  have hf : p.findProcedure? = q.findProcedure? := by
    funext n; simp only [UnorderedProgram.findProcedure?, hp]
  funext o m
  simp only [UnorderedProgram.virtualTargets, UnorderedProgram.dispatchTargets, UnorderedProgram.overriders, hanc, hf,
    hc, isSubtype_congr hc]

/-- A frame running a body of a procedure `p` of the input, related to its lowering by the
facts of `FrameRel`, whose body names nothing with the prefix `$heap` and whose
variables of a reference type are among those of `p`'s body, satisfies `FrameOK` for the types
`p`'s body declares. -/
theorem frameOK_of {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) {b : Body} (hb : p.body = some b)
    {refIns refPars : List (Core.Expression.Ident × LMonoTy)} {fr fr' : Fr} (hfb : fr.body = b)
    (hlower : lowerBody Γ refIns refPars fr.body = .ok fr'.body) (hthrows : fr'.throws = fr.throws)
    (hvars : VarsAgree fr'.vars fr.vars) (hexits : fr'.exits = fr.exits)
    (hexitsChk : ∀ c ∈ fr.exits, ChkCmd Γ (.cmd c))
    (hoff : ∀ x ∈ b.used ++ b.declared ++ b.handlers.map (·.binder), ¬ pfx.isPrefixOf x.name)
    (hrp : ∀ y m, (bodyRefVars Γ refPars b).lookup y = some m →
      (bodyRefVars Γ (refParams Γ p) b).lookup y = some m)
    (hin : HeapInputOK Γ) :
    FrameOK Γ Γ' refIns refPars (declAnn Γ p b) fr fr' := by
  have hst : ∀ x ∈ b.used, (stampVar? x.name).any pfx.isPrefixOf = false := fun x hx =>
    (reservedName_eq_false (run_reserved_off hrun _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨p, hp, by
        simp only [procVarNames, hb, Option.map_some, Option.getD_some, List.mem_append,
          List.mem_map]
        exact .inl (.inr ⟨x, by simp [hx], rfl⟩)⟩))))).2.2
  have hcv : ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, ∀ x ∈ compVars c,
      Core.CoreIdent.oldStr.isPrefixOf x.name = false := fun lb hlb c hc x hx => by
    have h := inputError_oldLocal (run_inputError hrun)
    simp only [oldLocal?, List.find?_eq_none] at h
    exact Bool.eq_false_iff.2 (h x (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by
      simp only [hb, Option.map_some, Option.getD_some, bodyCompVars]
      exact List.mem_flatMap.2 ⟨lb, hlb, List.mem_append_left _
        (List.mem_flatMap.2 ⟨c, hc, hx⟩)⟩⟩)))
  subst hfb
  obtain ⟨hco, hgo, hbo⟩ := body_off (Γ := Γ) (run_sfReadsOK hrun) (run_bodyCalls hrun hp
      hb) hoff hst hcv (run_progTimePure hrun hp _ hb)
      fun _ hlb _ hc _ he => run_stampNames_cmd hrun hp hb hlb hc he
  obtain ⟨-, hnt, hct⟩ := run_bodyChecks hrun hp hb
  refine ⟨⟨hlower, hthrows, hvars, hexits, hexitsChk, hco, hgo, hbo,
    fun lb hlb x t e md hc m hm =>
      (run_refVarsTyped hrun hp hb (hrp _ _ hm)).2 lb hlb x t e md hc rfl⟩,
    bodyTemps_pfx, ⟨fun g hg m hr => ?_, fun y m hy g hg he =>
      (run_refVarsTyped hrun hp hb (hrp y m hy)).1 g (List.mem_append_right _ hg) he⟩,
    fun g hg => run_declAnn_params hrun hp hb g (List.mem_append_right _ hg),
    fun c hc => ?_, fun c hc x t e md he m hm => ?_, fun hd hh m hm => ?_,
    fun y m hy => rv_declAnn hrun hp hb (hrp y m hy),
    fun c hc => (hin p hp _ hb c hc).1, fun c hc => (hin p hp _ hb c hc).2⟩
  · simp only [bodyRefVars, List.mem_append, List.mem_filterMap]
    exact .inr ⟨g, hg, by simp [hr]⟩
  · obtain ⟨lb, hlb, hc⟩ := List.mem_flatMap.mp hc
    simp only [callsTyped, List.all_eq_true] at hct
    have h := hct lb hlb c hc
    cases c with
    | call lhs q args md => exact callTyped_spec h
    | virtualCall lhs o m args md =>
      exact fun q hq => callTyped_spec (List.all_eq_true.mp h q
        (by rwa [virtualTargets_congr (p := (Program.unordered Γ).ctx) (q := Γ) rfl rfl] at hq))
    | _ => trivial
  · subst he
    obtain ⟨lb, hlb, hc⟩ := List.mem_flatMap.mp hc
    rw [ctx_eraseTy, ← run_declAnn_inits hrun hp hb lb hlb x t e md hc]
    exact hm
  · simp only [namesTyped, Bool.and_eq_true, List.all_eq_true] at hnt
    have h := hnt.2 hd hh
    simp only [declAnn] at hm
    cases hdt : declTyOf Γ p fr.body hd.binder.name with
    | none => simp [hdt] at hm
    | some t =>
      simp only [hdt, Option.all_some, isObjTy, beq_iff_eq] at h
      simp only [hdt, Option.bind_some, h] at hm
      exact (Option.some.inj hm).symm

/-! ## The temporaries are not constrained -/

/-- A name that no parameter of `ps` and no `init` of `b` declares at a constrained type is no
constrained variable. -/
theorem constrainedVars_none {Γ : UnorderedProgram} {ps : List (Core.Expression.Ident × LTy)}
    {b : Body} {y : String}
    (hps : ∀ xt ∈ ps, xt.1.name = y → constrainedName? Γ xt.2 = none)
    (hb : ∀ lb ∈ b.cfg.blocks, ∀ x t e md, IRCmd.cmd (.init x t e md) ∈ lb.2.cmds → x.name = y →
      constrainedName? Γ t = none) :
    (constrainedVars Γ ps (some b)).lookup y = none := by
  have hadd : ∀ m x t, m.lookup y = none → (x.name = y → constrainedName? Γ t = none) →
      (addConstrainedVar Γ m x t).lookup y = none := by
    intro m x t hm hx
    simp only [addConstrainedVar]
    split
    · rename_i n hn
      have hne : x.name ≠ y := fun h => by simp [hx h] at hn
      simp only [List.lookup, beq_false_of_ne (Ne.symm hne)]; exact hm
    · exact hm
  have hp : ∀ (qs : List (Core.Expression.Ident × LTy)) m, (∀ xt ∈ qs, xt.1.name = y →
      constrainedName? Γ xt.2 = none) → m.lookup y = none →
      (qs.foldl (fun m (x, t) => addConstrainedVar Γ m x t) m).lookup y = none := by
    intro qs
    induction qs with
    | nil => exact fun _ _ h => h
    | cons q qs ih =>
      intro m hq hm
      exact ih _ (fun xt h => hq xt (.tail _ h)) (hadd m q.1 q.2 hm (hq q (.head _)))
  have hc : ∀ (cs : List IRCmd) (m : List (String × String)), (∀ x t e md,
      IRCmd.cmd (.init x t e md) ∈ cs → x.name = y → constrainedName? Γ t = none) →
      m.lookup y = none →
      (cs.foldl (fun m c => match c with
        | IRCmd.cmd (.init x t _ _) => addConstrainedVar Γ m x t
        | _ => m) m).lookup y = none := by
    intro cs
    induction cs with
    | nil => exact fun _ _ h => h
    | cons c cs ih =>
      intro m hcs hm
      refine ih _ (fun x t e md h => hcs x t e md (.tail _ h)) ?_
      match c, hcs with
      | .cmd (.init x t e md), hcs => exact hadd m x t hm (hcs x t e md (.head _))
      | .cmd (.set ..), _ | .cmd (.assert ..), _ | .cmd (.check ..), _ | .cmd (.assume ..), _
      | .cmd (.cover ..), _ => exact hm
      | .new .., _ | .newArray .., _ | .readElem .., _
      | .writeElem .., _ | .arrayLength .., _ | .instanceOf .., _ | .instanceOfComponent .., _
      | .cast .., _ | .call .., _ | .virtualCall .., _ | .throw .., _ | .snapshot .., _ => exact hm
  have hbs : ∀ (bs : List (Label × LBlock)) (m : List (String × String)), (∀ lb ∈ bs, ∀ x t e md,
      IRCmd.cmd (.init x t e md) ∈ lb.2.cmds → x.name = y → constrainedName? Γ t = none) →
      m.lookup y = none →
      (bs.foldl (fun m (_, blk) => blk.cmds.foldl (fun m c => match c with
        | IRCmd.cmd (.init x t _ _) => addConstrainedVar Γ m x t
        | _ => m) m) m).lookup y = none := by
    intro bs
    induction bs with
    | nil => exact fun _ _ h => h
    | cons lb bs ih =>
      intro m hl hm
      exact ih _ (fun l h => hl l (.tail _ h)) (hc _ m (hl lb (.head _)) hm)
  simp only [constrainedVars]
  exact hbs _ _ hb (hp ps [] hps rfl)

/-- The lowering of a command declares only what the command declares. -/
theorem lowerCmd_init {Γ : UnorderedProgram} {rv : List (String × LMonoTy)} {c₀ : IRCmd}
    {cs : List IRCmd}
    (h : lowerCmd Γ rv c₀ = .ok cs) {x : Core.Expression.Ident} {t : LTy}
    {e : ExprOrNondet CortexExpression} {md : MD} (hx : IRCmd.cmd (.init x t e md) ∈ cs) :
    c₀ = .cmd (.init x t e md) := by
  have hchk : ∀ (a : Bool) (n : String) (e' : Expr) (md' : MD),
      IRCmd.cmd (.init x t e md) ∉ (checkOf Γ a n e' md').map IRCmd.cmd := by
    intro a n e' md' hm
    obtain ⟨c, hc, he⟩ := List.mem_map.mp hm
    simp only [checkOf] at hc
    split at hc
    · cases hc
    · split at hc <;> simp only [List.mem_singleton] at hc <;> subst hc <;> cases he
  cases c₀ with
  | new y k inits md' =>
    obtain ⟨wss, hwss, rfl⟩ := lowerCmd_new h
    exfalso
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | hx | hx
    · obtain ⟨c, hc, he⟩ := List.mem_map.mp hx
      obtain ⟨_, _, _, rfl⟩ := newChecks_assert c hc
      cases he
    · cases hx
    · obtain ⟨ws, hws, hx⟩ := List.mem_flatten.1 hx
      obtain ⟨rd, -, e₁, -, rfl⟩ := hwss.mem_right hws
      simp [writeSet, setTo] at hx
  | cmd c =>
    rcases lowerCmd_cmd_cases h with ⟨o, r, w, md', rfl⟩ | ⟨y, m, o, r, ty, md', rfl⟩ | ⟨-, -, rfl⟩
    · obtain ⟨d, -, rfl⟩ := lowerCmd_writeField h
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact absurd hx (hchk _ _ _ _)
      · simp [setTo] at hx
    · obtain ⟨d, -, rfl⟩ := lowerCmd_readField h
      cases List.mem_singleton.mp hx
    rcases List.mem_cons.mp hx with hx | hx
    · exact hx.symm
    · cases c with
      | init _ ty e' _ =>
        cases e' <;> simp only [nondetAssume] at hx
        · cases hx
        · split at hx <;> simp [assumeSafe] at hx
      | set l e' _ =>
        cases l <;> cases e' <;> simp only [nondetAssume] at hx
        all_goals first | cases hx | (split at hx <;> simp [assumeSafe] at hx)
      | _ => cases hx
  | readElem y a i ety md' | writeElem a i y ety md' | newArray y ety a md' =>
    obtain ⟨vs, m⟩ := ety
    cases vs with
    | cons => simp [lowerCmd] at h
    | nil =>
      simp only [lowerCmd] at h
      (repeat' split at h) <;> simp only [Except.ok.injEq] at h <;> subst h <;>
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, setTo,
          IRCmd.cmd.injEq, reduceCtorEq] at hx <;>
        (try split at hx) <;>
        simp_all
  | instanceOf x o t md =>
    obtain rfl := lowerCmd_instanceOf h
    simp at hx
  | _ =>
    simp only [lowerCmd, Except.ok.injEq] at h
    first
      | (subst h; simp at hx)
      | cases h

/-- `$Composite` and `Heap` are no constrained type of the output. -/
theorem constrainedName_api {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    constrainedName? (Program.unordered Γ').ctx (mono compositeTy) = none ∧
      constrainedName? (Program.unordered Γ').ctx (mono heapTy) = none := by
  have hc := run_heapNewClean hrun
  have hH := run_not_declares hrun "Heap" (by simp [declaredNames, apiTypes])
  have hk := (run_keeps hrun).2
  simp only [heapNewClean, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    Bool.or_eq_true, beq_iff_eq, not_or] at hc
  have hHc : ∀ c ∈ Γ.constrained, c.name ≠ "Heap" := fun c hc' he =>
    hH (by simp only [programNames, List.mem_append, List.mem_map]; exact
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨c, hc', he⟩)))))))
  simp only [constrainedName?, Program.ctx, hk, mono, compositeTy, heapTy, conTyName?,
    Option.filter, List.any_eq_true, beq_iff_eq]
  constructor
  · split
    · rename_i h; obtain ⟨c, hc', he⟩ := h; exact absurd he (hc.1 c hc').1.1
    · rfl
  · split
    · rename_i h; obtain ⟨c, hc', he⟩ := h; exact absurd he (hHc c hc')
    · rfl

/-- `int`, the type of the index and length temporaries, is no constrained type of the output. -/
private theorem constrainedName_int {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    constrainedName? (Program.unordered Γ').ctx (mono .int) = none := by
  have hc := run_heapNewClean hrun
  have hk := (run_keeps hrun).2
  simp only [heapNewClean, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    Bool.or_eq_true, beq_iff_eq, not_or] at hc
  simp only [constrainedName?, Program.ctx, hk, mono, conTyName?, Option.filter,
    List.any_eq_true, beq_iff_eq]
  split
  · rename_i h; obtain ⟨c, hc', he⟩ := h; exact absurd he (hc.1 c hc').2
  · rfl

/-- The temporaries of a lowered body are no constrained variable of it, for parameters and
`init`s of the input's body without the prefix `$heap`. -/
theorem lowered_temps_none {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {refIns refPars : List (Core.Expression.Ident × LMonoTy)} {b b' : Body}
    (hl : lowerBody Γ refIns refPars b = .ok b') {ps : List (Core.Expression.Ident × LTy)}
    (hps : ∀ xt ∈ ps, ¬ pfx.isPrefixOf xt.1.name)
    (hb : ∀ lb ∈ b.cfg.blocks, ∀ x t e md, IRCmd.cmd (.init x t e md) ∈ lb.2.cmds →
      ¬ pfx.isPrefixOf x.name) :
    ∀ q ∈ bodyTemps Γ b, (constrainedVars (Program.unordered Γ').ctx ps (some b')).lookup q.1 =
      none := by
  intro q hq
  have hqp := (bodyTemps_pfx q hq).1
  obtain ⟨blocks, hr, -, -, htl, -⟩ := lowerBody_ok hl
  have hhd : ∀ lb ∈ b'.cfg.blocks, lb ∈ blocks ∨ lb.2.cmds = entryDecls Γ refIns b := by
    unfold lowerBody at hl
    obtain ⟨bs, -, hl⟩ := (Except.bind_is_ok _ _ _).mp hl
    simp only [pure, Except.pure, Except.ok.injEq] at hl
    subst hl
    simp only [List.tail_cons] at htl
    subst htl
    intro lb hlb
    rcases List.mem_cons.mp hlb with rfl | h
    · exact .inr (by simp [entryDecls, bodyTemps])
    · exact .inl h
  refine constrainedVars_none (fun xt hxt he => absurd (he ▸ hqp) (hps xt hxt))
    fun lb hlb x t e md hc he => ?_
  rcases hhd lb hlb with h | h
  · obtain ⟨lb₀, hlb₀, -, -, css, hcss, hcmds⟩ := hr.exists_of_mem_right h
    rw [hcmds] at hc
    obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hc
    obtain ⟨c₀, hc₀, hlow⟩ := hcss.exists_of_mem_right hcs
    obtain rfl := lowerCmd_init hlow hc
    exact absurd (he ▸ hqp) (hb lb₀ hlb₀ x t e md hc₀)
  · rw [h] at hc
    simp only [entryDecls, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨y, -, hy⟩ | ⟨⟨z, u⟩, hzu, hy⟩
    · simp [assumeSafe] at hy
    · simp only [IRCmd.cmd.injEq, Cmd.init.injEq] at hy
      obtain ⟨-, rfl, -, -⟩ := hy
      cases bodyTemps_cases hzu; exact constrainedName_int hrun

end -- public section

end Cortex.HeapExplicit
