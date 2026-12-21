/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerDynamicSim
public import Strata.Languages.Cortex.LowerDynamicModel
public import Strata.Languages.Cortex.LangDef
public import Strata.Transform.Specification
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.AST
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.LowerDynamic
import all Strata.Languages.Cortex.LowerDynamicProps
import all Strata.Languages.Cortex.LowerDynamicRen
import all Strata.Languages.Cortex.LowerDynamicSim
import all Strata.DL.Lambda.Denote.LExprDenoteTyRename
import all Strata.DL.Lambda.LTy
import Strata.Languages.Cortex.LangDefProps

/-! # Correctness of `LowerDynamic`

`LowerDynamic.run` lowers `$toDynamic`/`$fromDynamic` to the constructors and destructors of a
datatype `$Box`, and renames the type `$Dynamic` to `$Box`. Its output reads back as its input
(`ctx_readBack`). Under a factory of the output whose interpretation is the input's pulled back
along the renaming, every run of the input from an entry has a run of the output from the
lowered entry, event by event with conditions of related values (`EvRel`).

## Key definitions

- `DynRin`, `DynRout`: the relations of the initial and final environments.
- `dynFrame`, `DynFramePre`: the entries.

## Key theorems

- `ctxRen_of_run`: the contexts of the input and the output are related (`CtxRen`).
- `lowerDynamic_overapproximates`.
-/

namespace Cortex.LowerDynamic

open Imperative Lambda Strata.Logic Imperative.Specification.Transform Cortex.Sem

public section

/-! ## The contexts -/

/-- The procedure `LowerDynamic` gives the procedure `pr`: its types renamed and its body
lowered (`lowerBody`). -/
@[expose] def renProc (pr : Procedure) : Procedure :=
  { pr with
    inputs := pr.inputs.map fun (x, t) => (x, mapLTyTys (LMonoTy.renCon dynamicTy boxTy) t)
    outputs := pr.outputs.map fun (x, t) => (x, mapLTyTys (LMonoTy.renCon dynamicTy boxTy) t)
    requires := pr.requires.map fun pre =>
      { pre with cond := mapExprMonoTys (LMonoTy.renCon dynamicTy boxTy) pre.cond }
    ensures := pr.ensures.map fun post =>
      { post with cond := mapExprMonoTys (LMonoTy.renCon dynamicTy boxTy) post.cond }
    body := pr.body.map lowerBody }

/-- A command with its expressions and types renamed by `LowerDynamic` mentions no `$Dynamic`. -/
theorem irDynFree_renamed (c : IRCmd) :
    IRDynFree (mapCmd (mapExprMonoTys (LMonoTy.renCon dynamicTy boxTy))
      (mapLTyTys (LMonoTy.renCon dynamicTy boxTy)) (mapLTyTys (LMonoTy.renCon dynamicTy boxTy))
      (mapLTyTys (LMonoTy.renCon dynamicTy boxTy)) c) := by
  have he := hasCon_dyn_renamed
  have ht := ltyHasCon_dyn_renamed
  cases c with
  | cmd k =>
    rcases k with ⟨x, t, e | _, md⟩ | ⟨x | _ | _, e | _, md⟩ | _ | _ | _ <;>
      simp [IRDynFree, mapCmd, mapBaseCmd, mapExprOrNondet, LowerGlobals.cmdExprs,
        LowerGlobals.eOrN, cmdTys, mapLocExprs, Location.exprs, he, ht]
  | new x ty inits md =>
    refine ⟨?_, by simp [cmdTys, mapCmd]⟩
    simp only [mapCmd, LowerGlobals.cmdExprs, List.map_map, List.mem_map]
    rintro _ ⟨⟨r, e⟩, -, rfl⟩
    exact he e
  | «opaque» x ty tag keys md =>
    refine ⟨?_, ?_⟩
    · simp only [mapCmd, LowerGlobals.cmdExprs, List.map_map, List.mem_map]
      rintro _ ⟨⟨k, kt⟩, -, rfl⟩
      exact he k
    · simp only [mapCmd, cmdTys, List.map_map, List.mem_cons, List.mem_map]
      rintro _ (rfl | ⟨⟨k, kt⟩, -, rfl⟩)
      · exact ht ty
      · exact ht kt
  | _ => simp [IRDynFree, mapCmd, LowerGlobals.cmdExprs, cmdTys, he, ht]

/-- A lowered body mentions no `$Dynamic`. -/
theorem bodyDynFree_lowerBody (b : Body) : BodyDynFree (lowerBody b) := by
  intro lb hlb
  simp only [lowerBody, mapBody, List.mem_map] at hlb
  obtain ⟨⟨l, blk⟩, -, rfl⟩ := hlb
  refine ⟨fun c hc => ?_, fun e he => ?_⟩
  · simp only [mapBlock, List.mem_flatMap, List.mem_singleton] at hc
    obtain ⟨c₀, -, rfl⟩ := hc
    exact irDynFree_renamed c₀
  · simp only [mapBlock] at he
    generalize blk.transfer = tr at he
    cases tr <;> simp only [TransferCmd.guards, TransferCmd.mapGuard_condGoto,
      TransferCmd.mapGuard_finish, TransferCmd.mapGuard_nondetGoto, ExprOrNondet.toList_det,
      ExprOrNondet.toList_nondet, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact hasCon_dyn_renamed _

/-- The part of `LowerDynamic`'s output the relation reads. -/
theorem run_ctx {p p' : UnorderedProgram} (h : run p = .ok p') :
    (Program.unordered p').ctx =
      { composites := p.composites.map fun c => { c with fields := c.fields.map fun fd =>
          { fd with ty := mapLTyTys (LMonoTy.renCon dynamicTy boxTy) fd.ty } }
        constrained := p.constrained.map fun c =>
          { c with base := mapLTyTys (LMonoTy.renCon dynamicTy boxTy) c.base,
                   constraint := mapExprMonoTys (LMonoTy.renCon dynamicTy boxTy) c.constraint }
        globals := p.globals.map fun (x, t) => (x, mapLTyTys (LMonoTy.renCon dynamicTy boxTy) t)
        procedures := p.procedures.map renProc } := by
  simp only [run, Except.ok.injEq] at h
  subst h
  simp only [Program.ctx, UnorderedProgram.mapTys, UnorderedProgram.mapMonoTys,
    mapProgramMonoTys, UnorderedProgram.mapProcedures, mapMonoTy_dyn, List.map_map,
    UnorderedProgram.mk.injEq, true_and]
  refine List.map_congr_left fun pr _ => ?_
  simp only [Function.comp_apply, renProc, Option.map_map]
  have hd : (mapMonoTy fun n => if (n == dynamicTy) = true then some (tcon boxTy) else none) =
      LMonoTy.renCon dynamicTy boxTy := mapMonoTy_dyn
  rw [hd]
  rfl

/-- **The contexts of `LowerDynamic`'s input and output are related**, for an input that reads
back (`CtxReady`), in which `$Box` and `$Dynamic` name no type, no constrained type is named
like a field type whose name the renaming changes, and no tag or field constant reads back as
another operator. -/
theorem ctxRen_of_run {p p' : UnorderedProgram} (h : run p = .ok p')
    (hr : CtxReady (Program.unordered p).ctx)
    (hn : NamesFree boxTy dynamicTy (Program.unordered p).ctx)
    (hm : MangleStable dynamicTy boxTy (Program.unordered p).ctx)
    (hb : BoxNamesFree (Program.unordered p).ctx) :
    CtxRen (Program.unordered p).ctx (Program.unordered p').ctx := by
  have hrb := ctx_readBack h hr
  have hn' : NamesFree boxTy dynamicTy (Program.unordered p').ctx :=
    namesFree_sigCtx (hrb ▸ sigCtx_namesFree hn)
  have hR : ∀ t : LTy, ltyHasCon dynamicTy (mapLTyTys (LMonoTy.renCon dynamicTy boxTy) t) = false :=
    ltyHasCon_dyn_renamed
  rw [run_ctx h] at hrb hn' ⊢
  refine ⟨hrb, hn', hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_map]
    rintro _ ⟨c, -, rfl⟩ fd hfd
    simp only [List.mem_map] at hfd
    obtain ⟨fd, -, rfl⟩ := hfd
    exact hR _
  · simp only [List.mem_map]
    rintro _ ⟨c, -, rfl⟩
    exact hR _
  · simp only [List.mem_map]
    rintro _ ⟨c, -, rfl⟩
    exact hasCon_dyn_renamed _
  · intro t ht hne k' hk'
    simp only [List.mem_map] at hk'
    obtain ⟨k, hk, rfl⟩ := hk'
    have hu : (sigTy boxTy dynamicTy t).hasCon boxTy = false := LMonoTy.hasCon_renCon (by decide) t
    have hback : sigTy dynamicTy boxTy (sigTy boxTy dynamicTy t) = t := LMonoTy.renCon_renCon t ht
    have h := hm _ hu
    rw [MangleStableAt, hback] at h
    obtain ⟨h1, h2⟩ := h (Ne.symm hne) k hk
    exact ⟨h2, h1⟩
  · simp only [List.mem_map]
    rintro _ ⟨pr, -, rfl⟩
    refine ⟨fun xt hxt => ?_, fun pre hpre => ?_, fun post hpost => ?_, fun b hb => ?_⟩
    · simp only [renProc, ← List.map_append, List.mem_map] at hxt
      obtain ⟨xt₀, -, rfl⟩ := hxt
      exact hR _
    · simp only [renProc, List.mem_map] at hpre
      obtain ⟨pre₀, -, rfl⟩ := hpre
      exact hasCon_dyn_renamed _
    · simp only [renProc, List.mem_map] at hpost
      obtain ⟨post₀, -, rfl⟩ := hpost
      exact hasCon_dyn_renamed _
    · simp only [renProc, Option.map_eq_some_iff] at hb
      obtain ⟨b₀, -, rfl⟩ := hb
      exact bodyDynFree_lowerBody b₀
  · simp only [List.mem_map]
    rintro _ ⟨xt, -, rfl⟩
    exact hR _
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [List.mem_map]
    rintro _ ⟨k, hk, rfl⟩ m hm'
    exact hr.components k hk m hm'
  · simp only [List.mem_map]
    rintro _ ⟨k, hk, rfl⟩ e he
    exact hr.witnesses k hk e he

/-! ## The relations of the theorem -/

/-- The output's initial environment is the input's under a factory whose interpretation is the
input's pulled back along the renaming of `$Box` to `$Dynamic`, whose constructors are box
constructors `$Box$t : t → $Box` or mention neither `$Box` nor `$Dynamic`, and under which every
ground type has a value safe in every heap (`FacRen`), with the input's values renamed
(`StoreRen`); the input's factory resolves `Bool.Not` to Core's negation. -/
@[expose] def DynRin (ρ ρ' : Imperative.Env Core.Expression) : Prop :=
  FacRen boxTy dynamicTy boxOp ρ.factory ρ'.factory ∧
    StoreRen boxTy dynamicTy ρ.factory ρ.store ρ'.store ∧
    ρ.factory.factory["Bool.Not"]? = some (boolNotFunc (T := Core.CoreLParams)).func

/-- The output's final environment is the input's under related factories, with related
values. -/
@[expose] def DynRout (ρ ρ' : Imperative.Env Core.Expression) : Prop :=
  FacRen boxTy dynamicTy boxOp ρ.factory ρ'.factory ∧
    StoreRen boxTy dynamicTy ρ.factory ρ.store ρ'.store

/-- The entry of the output: the entry with the body of its frame lowered and its
postconditions' types renamed. -/
@[expose] def dynFrame (e : Entry) : Option Entry :=
  some ⟨{ e.frame with body := lowerBody e.frame.body }, e.ensures.map fun post =>
    { post with cond := mapExprMonoTys (LMonoTy.renCon dynamicTy boxTy) post.cond }⟩

/-- The entry `e` runs a procedure of `Γ`: the body of its frame and its postconditions are those
of the procedure of its name. -/
@[expose] def DynFramePre (Γ : UnorderedProgram) (e : Entry) : Prop :=
  ∃ p, Γ.findProcedure? e.frame.proc = some p ∧ p.body = some e.frame.body ∧ p.ensures = e.ensures

/-- A procedure of the input is related to the procedure `LowerDynamic` gives it. -/
theorem procRen_renProc {p p' : UnorderedProgram} (h : run p = .ok p')
    (hr : CtxReady (Program.unordered p).ctx) (hc : CtxRen (Program.unordered p).ctx
      (Program.unordered p').ctx) {pr : Procedure} (hp : pr ∈ p.procedures) :
    ProcRen pr (renProc pr) := by
  have hrb := ctx_readBack h hr
  rw [run_ctx h] at hrb hc
  have hl := congrArg UnorderedProgram.procedures hrb
  simp only [sigCtx, List.map_map, Program.ctx] at hl
  have hpr := (List.map_eq_map_iff.1 hl) pr hp
  obtain ⟨h1, h2, h3, h4⟩ := hc.procsDyn (renProc pr) (List.mem_map_of_mem hp)
  exact ⟨hpr, h1, h2, h3, h4⟩

/-- A procedure whose body is `b`, with its body set to `b`, is itself. -/
private theorem with_body {pr : Procedure} {b : Body} (h : pr.body = some b) :
    { pr with body := some b } = pr := by
  cases pr; simp_all

/-- **The entry configurations of a frame of a procedure `pr` and of the frame with its body
lowered are related**, from related initial environments. -/
theorem entry_rel {p p' : UnorderedProgram} (h : run p = .ok p')
    (hr : CtxReady (Program.unordered p).ctx)
    (hc : CtxRen (Program.unordered p).ctx (Program.unordered p').ctx) {st : Frame}
    {pr : Procedure} (hfp : (Program.unordered p).ctx.findProcedure? st.proc = some pr)
    (hpb : pr.body = some st.body) {ρ ρ' : Imperative.Env Core.Expression} (hρ : DynRin ρ ρ')
    (htags : ∀ t t', t ≠ t' →
      apiFails ρ.factory [] (.eq Core.coreLoc (arrayTagT t) (arrayTagT t'))) :
    CfgRel (Program.unordered p).ctx (Program.unordered p').ctx ρ.factory
      (st.entryCfg (Program.unordered p).ctx ρ)
      (({ st with body := lowerBody st.body } : Frame).entryCfg (Program.unordered p').ctx ρ') := by
  have hpm : pr ∈ p.procedures := List.mem_of_find?_eq_some hfp
  have hpr := procRen_renProc h hr hc hpm
  obtain ⟨-, -, -, hbody⟩ := hr.procs pr hpm
  have hb : BodyRel st.body (lowerBody st.body) :=
    ⟨sigBody_lowerBody (hbody st.body hpb), bodyDynFree_lowerBody _⟩
  have hof : st.procOf (Program.unordered p).ctx = pr := by
    simp only [Frame.procOf, hfp]
    exact with_body hpb
  have hfp' : (Program.unordered p').ctx.findProcedure? st.proc = some (renProc pr) := by
    rw [run_ctx h]
    simp only [UnorderedProgram.findProcedure?, List.find?_map]
    have : ((fun x : Procedure => x.name == st.proc) ∘ renProc) = fun x => x.name == st.proc := rfl
    rw [this]
    simp only [Option.map_eq_some_iff]
    exact ⟨pr, hfp, rfl⟩
  have hof' : ({ st with body := lowerBody st.body } : Frame).procOf (Program.unordered p').ctx =
      renProc pr := by
    simp only [Frame.procOf, hfp']
    exact with_body (by simp [renProc, hpb])
  obtain ⟨hf, hσ, -⟩ := hρ
  simp only [Frame.entryCfg, CfgRel, Frame.toFr, hof, hof']
  refine ⟨hb.entry, ⟨_, _, rfl, rfl, hb, rfl, hc.procVars hpr, procVars_constrained _ _,
    (hc.procVars hpr ▸ procVars_constrained _ _ :), hc.exitChecks_rel hpr⟩,
    rel₂_map (fun _ _ h => h.cmd) (hc.entryChecks_rel hpr), ?_, ⟨hf, hσ, ?_, htags, .none⟩, trivial⟩
  · rw [hb.entry]
    refine ⟨rfl, ?_⟩
    simp only [TransferCmd.jump, TransferCmd.guards]
    decide
  · simp only [entryHeap]
    rcases option_rel_cases (hσ entryHeapVar) with ⟨h1, h2⟩ | ⟨v, v', h1, h2, hv⟩
    · rw [h1, h2]
      simp only [Option.getD_none]
      rw [hf.model.tc]
      exact valRen_ofBool false
    · rw [h1, h2]
      exact hv

mutual
/-- Renaming keeps the variables the erasure of an expression reads. -/
theorem hfvs_renSig (a b : String) (on : String → String) :
    ∀ e : Expr, LocExpr.hfvs (Expr.renSig a b on e) = LocExpr.hfvs e
  | .const .. | .op .. | .bvar .. => by simp [Expr.renSig, LocExpr.hfvs]
  | .read _ l _ => by simp only [Expr.renSig, LocExpr.hfvs]; exact hfvs_renSig_loc a b on l
  | .abs _ _ _ e => by simp only [Expr.renSig, LocExpr.hfvs]; exact hfvs_renSig a b on e
  | .quant _ _ _ _ x y | .app _ x y | .eq _ x y => by
    simp only [Expr.renSig, LocExpr.hfvs, hfvs_renSig a b on x, hfvs_renSig a b on y]
  | .ite _ c x y => by
    simp only [Expr.renSig, LocExpr.hfvs, hfvs_renSig a b on c, hfvs_renSig a b on x,
      hfvs_renSig a b on y]
/-- `hfvs_renSig` for a location. -/
theorem hfvs_renSig_loc (a b : String) (on : String → String) :
    ∀ l : Location, Location.hfvs (Location.renSig a b on l) = Location.hfvs l
  | .var _ => by simp [Location.renSig, Location.hfvs]
  | .field r _ => by simp only [Location.renSig, Location.hfvs, hfvs_renSig a b on r]
  | .elem x i => by
    simp only [Location.renSig, Location.hfvs, hfvs_renSig a b on x, hfvs_renSig a b on i]
end

mutual
/-- Setting the metadata keeps the variables the erasure of an expression reads. -/
theorem hfvs_coreMd : ∀ e : Expr, LocExpr.hfvs (Expr.coreMd e) = LocExpr.hfvs e
  | .const .. | .op .. | .bvar .. => by simp [Expr.coreMd, LocExpr.hfvs]
  | .read _ l _ => by simp only [Expr.coreMd, LocExpr.hfvs]; exact hfvs_coreMd_loc l
  | .abs _ _ _ e => by simp only [Expr.coreMd, LocExpr.hfvs]; exact hfvs_coreMd e
  | .quant _ _ _ _ x y | .app _ x y | .eq _ x y => by
    simp only [Expr.coreMd, LocExpr.hfvs, hfvs_coreMd x, hfvs_coreMd y]
  | .ite _ c x y => by
    simp only [Expr.coreMd, LocExpr.hfvs, hfvs_coreMd c, hfvs_coreMd x, hfvs_coreMd y]
/-- `hfvs_coreMd` for a location. -/
theorem hfvs_coreMd_loc : ∀ l : Location, Location.hfvs (Location.coreMd l) = Location.hfvs l
  | .var _ => by simp [Location.coreMd, Location.hfvs]
  | .field r _ => by simp only [Location.coreMd, Location.hfvs, hfvs_coreMd r]
  | .elem x i => by simp only [Location.coreMd, Location.hfvs, hfvs_coreMd x, hfvs_coreMd i]
end

/-- A signature map keeps the variables the erasure of an expression reads. -/
theorem hfvs_sigExpr (a b : String) (on : String → String) (e : Expr) :
    LocExpr.hfvs (sigExpr a b on e) = LocExpr.hfvs e :=
  (hfvs_coreMd _).trans (hfvs_renSig a b on e)

/-- A signature map keeps the variables an expression reads. -/
theorem fvs_sigExpr (a b : String) (on : String → String) (e : Expr) :
    LocExpr.fvs (sigExpr a b on e) = LocExpr.fvs e :=
  getFvars_sigExpr a b on e

/-- A signature map keeps the variables a command reads. -/
theorem usedVars_sig (a b : String) (on : String → String) (c : IRCmd) :
    (sigIRCmd a b on c).usedVars = c.usedVars := by
  cases c with
  | cmd k =>
    rcases k with ⟨x, t, e | _, md⟩ | ⟨x | _ | _, e | _, md⟩ | _ | _ | _ <;>
      simp [sigIRCmd, mapCmd, mapBaseCmd, mapExprOrNondet, mapLocExprs, IRCmd.usedVars,
        IRCmd.exprs, Location.exprs, fvs_sigExpr, hfvs_sigExpr]
  | _ => simp [sigIRCmd, mapCmd, IRCmd.usedVars, IRCmd.exprs, hfvs_sigExpr, List.flatMap_map]

/-- A signature map keeps the variables a command updates and declares. -/
theorem updated_sig (a b : String) (on : String → String) (c : IRCmd) :
    (sigIRCmd a b on c).updated = c.updated ∧ (sigIRCmd a b on c).declared = c.declared := by
  cases c with
  | cmd k =>
    rcases k with ⟨x, t, e | _, md⟩ | ⟨x | _ | _, e | _, md⟩ | _ | _ | _ <;>
      simp [sigIRCmd, mapCmd, mapBaseCmd, mapExprOrNondet, mapLocExprs, IRCmd.updated,
        IRCmd.declared, Location.assigned]
  | _ => simp [sigIRCmd, mapCmd, IRCmd.updated, IRCmd.declared]

/-- A signature map keeps the variables a body uses and declares. -/
theorem used_sigBody (a b : String) (on : String → String) (bd : Body) :
    (sigBody a b on bd).used = bd.used ∧ (sigBody a b on bd).declared = bd.declared := by
  constructor
  · simp only [Body.used, sigBody, mapBody, List.flatMap_map, mapBlock, flatMap_singleton_map]
    congr 1
    funext lb
    congr 1
    · congr 1
      funext c
      rw [usedVars_sig, (updated_sig a b on c).1]
    · cases lb.2.transfer <;> simp [hfvs_sigExpr]
  · simp only [Body.declared, sigBody, mapBody, List.flatMap_map, mapBlock, flatMap_singleton_map]
    congr 1
    funext lb
    congr 1
    funext c
    exact (updated_sig a b on c).2

/-- Related bodies use and declare the same variables. -/
theorem BodyRel.used {b b' : Body} (h : BodyRel b b') :
    b'.used = b.used ∧ b'.declared = b.declared := by
  rw [← (used_sigBody boxTy dynamicTy boxOp b').1, ← (used_sigBody boxTy dynamicTy boxOp b').2,
    h.1, (used_sigBody _ _ _ b).1, (used_sigBody _ _ _ b).2]
  exact ⟨rfl, rfl⟩

/-- Related bodies in related contexts check their handlers alike. -/
theorem CtxRen.checkHandlers {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ') {b b' : Body}
    (h : BodyRel b b') : b'.checkHandlers Γ' = b.checkHandlers Γ := by
  have hl : b'.cfg.labels = b.cfg.labels := by
    have := congrArg (fun x : Body => x.cfg.labels) h.1
    simpa [sigBody, mapBody, CFG.labels, List.map_map, Function.comp_def] using this
  simp only [Body.checkHandlers, hl, h.handlers, hc.findComposite_isSome]

/-- The procedures of `LowerDynamic`'s output by name. -/
theorem findProcedure_out {p p' : UnorderedProgram} (h : run p = .ok p') (n : ProcName) :
    (Program.unordered p').ctx.findProcedure? n =
      ((Program.unordered p).ctx.findProcedure? n).map renProc := by
  rw [run_ctx h]
  simp only [UnorderedProgram.findProcedure?, List.find?_map, Program.ctx]
  rfl

/-- A value is of the erasure of a type of the input exactly when a related value is of the
erasure of the renamed type in the output. -/
theorem CtxRen.valueOfTy_erase {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ') {f f' : Fac}
    (hf : FacRen boxTy dynamicTy boxOp f f') {v v' : SemValue}
    (hv : ValRen boxTy dynamicTy f.model.tcInterp v v') {t : LTy}
    (ht : ltyHasCon boxTy t = false) :
    HasVal.valueOfTy (P := Core.Expression) f v (eraseTy Γ t) ↔
      HasVal.valueOfTy (P := Core.Expression) f' v'
        (eraseTy Γ' (mapLTyTys (LMonoTy.renCon dynamicTy boxTy) t)) := by
  rcases t with ⟨vs, m⟩
  have hd : ltyHasCon dynamicTy (eraseTy Γ' (mapLTyTys (LMonoTy.renCon dynamicTy boxTy)
      (.forAll vs m))) = false :=
    hasCon_eraseMono (by decide) hc.constrainedDyn (LMonoTy.hasCon_renCon (by decide) m)
  rw [← valueOfTy_ren hf hv hd]
  simp only [ltyHasCon] at ht
  simp only [eraseTy, mapLTyTys, sigLTy, sigTy,
    ← hc.eraseMono (LMonoTy.hasCon_renCon (a := dynamicTy) (b := boxTy) (by decide) m),
    LMonoTy.renCon_renCon m ht]

/-- `filterMap` of two functions that agree on the list. -/
private theorem filterMap_congr {α β : Type _} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h x (.head _),
      filterMap_congr fun y hy => h y (.tail _ hy)]

/-- An input with a safety fact has a type with a safety fact. -/
private theorem hasSafeT_of_mem_refInputs {Γ : UnorderedProgram} {p : Procedure}
    {xt : Core.Expression.Ident × LMonoTy} (h : xt ∈ Sem.refInputs Γ p) : hasSafeT xt.2 = true := by
  obtain ⟨_, -, h⟩ := List.mem_filterMap.1 h
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold safeMono? at hm
  split at hm
  · split at hm
    · cases hm
      assumption
    · cases hm
  · cases hm

/-- The inputs with a safety fact of a procedure of the input are those of the procedure the
output gives it. -/
theorem CtxRen.refInputs {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ') {pr : Procedure}
    (hp : ∀ xt ∈ pr.inputs ++ pr.outputs, ltyHasCon boxTy xt.2 = false) :
    Sem.refInputs Γ' (renProc pr) = Sem.refInputs Γ pr := by
  simp only [Sem.refInputs, renProc, List.filterMap_map]
  refine filterMap_congr fun xt hxt => ?_
  obtain ⟨x, vs, m⟩ := xt
  have hm : m.hasCon boxTy = false := hp (x, .forAll vs m) (List.mem_append_left _ hxt)
  have hd : (Sem.eraseMono Γ' (m.renCon dynamicTy boxTy)).hasCon dynamicTy = false :=
    hasCon_eraseMono (by decide) hc.constrainedDyn (LMonoTy.hasCon_renCon (by decide) m)
  have he : Sem.eraseMono Γ m =
      (Sem.eraseMono Γ' (m.renCon dynamicTy boxTy)).renCon boxTy dynamicTy := by
    rw [← hc.eraseMono (LMonoTy.hasCon_renCon (a := dynamicTy) (b := boxTy) (by decide) m),
      LMonoTy.renCon_renCon m hm]
  rcases vs with _ | ⟨y, ys⟩
  · simp only [Function.comp_apply, safeMono?, eraseTy, mapLTyTys, he, hasSafeT_renCon hd]
    split
    · rename_i hs
      rw [(fixed_of_hasSafeT hs).2]
    · rfl
  · rfl

/-- The output's initial environment is well formed for a frame of a procedure `pr` with its body
lowered. -/
theorem initEnvWF_out {p p' : UnorderedProgram} (h : run p = .ok p')
    (hr : CtxReady (Program.unordered p).ctx)
    (hc : CtxRen (Program.unordered p).ctx (Program.unordered p').ctx) {st : Frame}
    {pr : Procedure} (hfp : (Program.unordered p).ctx.findProcedure? st.proc = some pr)
    (hpb : pr.body = some st.body) {ρ ρ' : Imperative.Env Core.Expression} (hρ : DynRin ρ ρ')
    {params : Core.Logic.InitEnvWFParams}
    (hwf : CortexInitEnvWF (Program.unordered p).ctx params st ρ) :
    CortexInitEnvWF (Program.unordered p').ctx params { st with body := lowerBody st.body } ρ' := by
  obtain ⟨hf, hσ, hBN⟩ := hρ
  have hpm : pr ∈ p.procedures := List.mem_of_find?_eq_some hfp
  obtain ⟨-, -, -, hbody⟩ := hr.procs pr hpm
  have hb : BodyRel st.body (lowerBody st.body) :=
    ⟨sigBody_lowerBody (hbody st.body hpb), bodyDynFree_lowerBody _⟩
  have hsome : ∀ x, (ρ'.store x).isSome = (ρ.store x).isSome := fun x => by
    rcases option_rel_cases (hσ x) with ⟨h1, h2⟩ | ⟨v, v', h1, h2, -⟩ <;> simp [h1, h2]
  have hval : ∀ x v', ρ'.store x = some v' →
      ∃ v, ρ.store x = some v ∧ ValRen boxTy dynamicTy ρ.factory.model.tcInterp v v' := by
    intro x v' hx
    rcases option_rel_cases (hσ x) with ⟨-, h2⟩ | ⟨v, v₁, h1, h2, hv⟩
    · rw [hx] at h2; cases h2
    · rw [hx] at h2; cases h2; exact ⟨v, h1, hv⟩
  have hparams : ∀ q, (Program.unordered p').ctx.findProcedure? st.proc = some q →
      q = renProc pr := by
    intro q hq
    rw [findProcedure_out h, hfp] at hq
    exact (Option.some.inj hq).symm
  refine
    { toWellFormedSemanticEvalBase := Core.coreEvaluator_WellFormedSemanticEvalBase _
      bool := Core.coreEvaluator_WellFormedSemanticEvalBool _ (by rw [hf.funcs]; exact hBN)
      int := Core.coreEvaluator_WellFormedSemanticEvalInt _
      mono := Core.coreEvaluator_WellFormedSemanticEvalMono _
      storeWellDefined := fun x v' hx => by
        obtain ⟨v, -, hv⟩ := hval x v' hx
        exact hv.tc_eq'.trans hf.model.tc.symm
      refTag := hc.refTag hf hwf.refTag
      heapApi := hc.heapApi hf hwf.heapApi
      procsWF := ?_
      entryHandlers := by rw [hc.checkHandlers hb]; exact hwf.entryHandlers
      entryReadsDefined := fun x hx hnd => by
        rw [hb.used.1] at hx
        rw [hb.used.2] at hnd
        rw [hsome]; exact hwf.entryReadsDefined x hx hnd
      entryDeclaredUndefined := fun x hx => by
        rw [hb.used.2] at hx
        have := hwf.entryDeclaredUndefined x hx
        rcases option_rel_cases (hσ x) with ⟨-, h2⟩ | ⟨v, v', h1, -, -⟩
        · exact h2
        · rw [this] at h1; cases h1
      globalsTyped := ?_
      paramsTyped := ?_
      inputsBound := Frame.inputsBound_of (st := st) rfl (fun q hq => by
        obtain rfl := hparams q hq
        exact ⟨pr, hfp, by simp [renProc, List.map_map, Function.comp_def]⟩)
        (fun x h => (hsome x).trans h) hwf.inputsBound
      entryHeap := ?_
      entryRefsBound := ?_
      reservedFresh := fun n hn hs ps hps => hwf.reservedFresh n hn (hsome n ▸ hs) ps hps }
  · have hps := congrArg UnorderedProgram.procedures (run_ctx h)
    intro q hq b' hb'
    rw [hps, List.mem_map] at hq
    obtain ⟨pr₀, hpr₀, rfl⟩ := hq
    simp only [renProc, Option.map_eq_some_iff] at hb'
    obtain ⟨b₀, hb₀, rfl⟩ := hb'
    obtain ⟨-, -, -, hbody₀⟩ := hr.procs pr₀ hpr₀
    obtain ⟨h1, h2, h3⟩ := hwf.procsWF pr₀ hpr₀ b₀ hb₀
    refine ⟨by simpa [renProc, List.map_map, Function.comp_def] using h1,
      by simpa [renProc, List.map_map, Function.comp_def] using h2, ?_⟩
    rw [hc.checkHandlers ⟨sigBody_lowerBody (hbody₀ b₀ hb₀), bodyDynFree_lowerBody _⟩]
    exact h3
  · have hgs := congrArg UnorderedProgram.globals (run_ctx h)
    intro xt' hxt' v' hv'
    rw [hgs, List.mem_map] at hxt'
    obtain ⟨xt, hxt, rfl⟩ := hxt'
    obtain ⟨v, hv, hr'⟩ := hval _ v' hv'
    exact (hc.valueOfTy_erase hf hr' (hr.globals xt hxt)).1 (hwf.globalsTyped xt hxt v hv)
  · intro q hq xt' hxt' v' hv'
    obtain rfl := hparams q hq
    have hxt : xt' ∈ (pr.inputs ++ pr.outputs).map fun (x, t) =>
        (x, mapLTyTys (LMonoTy.renCon dynamicTy boxTy) t) := by
      simpa [renProc] using hxt'
    rw [List.mem_map] at hxt
    obtain ⟨xt, hxt, rfl⟩ := hxt
    obtain ⟨v, hv, hr'⟩ := hval _ v' hv'
    exact (hc.valueOfTy_erase hf hr' ((hr.procs pr hpm).1 xt hxt)).1
      (hwf.paramsTyped pr hfp xt hxt v hv)
  · obtain ⟨h₀, hh, hty, hwt⟩ := hwf.entryHeap
    rcases option_rel_cases (hσ entryHeapVar) with ⟨h1, -⟩ | ⟨v, h', h1, h2, hr'⟩
    · rw [hh] at h1; cases h1
    rw [hh] at h1
    cases h1
    exact ⟨h', h2, (isOfTy_ren hf hr' (t := heapTy) (by decide)).1 (renCon_heapTy ▸ hty),
      wellTagged_ren hf hc.compNames (fun c h => (hc.boxNames c h).1) hr' hwt⟩
  · intro q hq hin x hx
    obtain rfl := hparams q hq
    rw [hc.refInputs (hr.procs pr hpm).1] at hx
    have hin' : pr.inputs.map Prod.fst = st.inputs := by
      simpa [renProc, List.map_map, Function.comp_def] using hin
    obtain ⟨v, hv, hty⟩ := hwf.entryRefsBound pr hfp hin' x hx
    rcases option_rel_cases (hσ x.1) with ⟨h1, -⟩ | ⟨v₁, v', h1, h2, hr'⟩
    · rw [hv] at h1; cases h1
    rw [hv] at h1
    cases h1
    obtain ⟨hx₁, hx₂⟩ := fixed_of_hasSafeT (hasSafeT_of_mem_refInputs hx)
    exact ⟨v', h2, (isOfTy_ren hf hr' hx₁).1 (by rwa [hx₂])⟩

/-- **`LowerDynamic` overapproximates its input.** For an input that reads back after the pass
(`CtxReady`), in which `$Box` and `$Dynamic` name no type (`NamesFree`), no constrained type is
named like a field type whose name the renaming of `$Dynamic` to `$Box` changes
(`MangleStable`), and no tag or field constant has a name that reads back as a box operator
(`BoxNamesFree`): from an initial environment whose factory pulls back the input's along the
renaming, with the input's values renamed (`DynRin`), every run of the input from an entry of one
of its procedures (`DynFramePre`), postconditions asserted after a normal return included, has a
run of the output from the lowered entry (`dynFrame`), event by event with the same kinds, labels
and metadata and conditions of related values (`EvRel`), and a run that ends has one that ends in
related environments (`DynRout`); the initial environment is well formed for the output. -/
theorem lowerDynamic_overapproximates {p p' : UnorderedProgram} (hrun : run p = .ok p')
    (hr : CtxReady (Program.unordered p).ctx)
    (hn : NamesFree boxTy dynamicTy (Program.unordered p).ctx)
    (hm : MangleStable dynamicTy boxTy (Program.unordered p).ctx)
    (hb : BoxNamesFree (Program.unordered p).ctx) (params : Core.Logic.InitEnvWFParams) :
    OverapproximatesTracesUptoWhen EvRel DynRin DynRout
      (EventLang.cortex (.unordered p)) (EventLang.cortex (.unordered p'))
      dynFrame (DynFramePre (Program.unordered p).ctx) params params := by
  rintro e e' hT ⟨pr, hfp, hpb, hpe⟩ ρ₀ ρ₀' hρ hwf
  have hc := ctxRen_of_run hrun hr hn hm hb
  have he := entry_rel hrun hr hc hfp hpb hρ hwf.refTag.arrayTagsDistinct
  have hens : List.Rel₂ PostRel e.ensures (e.ensures.map fun post =>
      { post with cond := mapExprMonoTys (LMonoTy.renCon dynamicTy boxTy) post.cond }) :=
    hpe ▸ (procRen_renProc hrun hr hc (List.mem_of_find?_eq_some hfp)).ensures_rel
  have hend : ∀ ρ tr, ReflTransTrace (StepProc (Program.unordered p).ctx
      (EvalIRCmd (Program.unordered p).ctx)) ((EventLang.cortex (.unordered p)).stmtCfg e ρ₀) tr
      (.done ρ) → ∃ ρ'' tr', ReflTransTrace (StepProc (Program.unordered p').ctx
        (EvalIRCmd (Program.unordered p').ctx)) ((EventLang.cortex (.unordered p')).stmtCfg e' ρ₀')
        tr' (.done ρ'') ∧ DynRout ρ ρ'' ∧ EvRel tr tr' := by
    intro ρ tr htr
    cases hT
    obtain ⟨s, evs, rfl, hbr, rfl⟩ := StepProc.run_done_iff.1 htr
    obtain ⟨c', tr', h', hev, hcr⟩ := hc.trace_sim hbr _ _ he
    rcases c' with _ | _ | s' | _ <;> try exact absurd hcr id
    exact ⟨_, _, StepProc.run_done h', ⟨hcr.1.fac, hcr.1.store⟩,
      hev.append (hc.ensuresEvents_ren hens _ _ hρ.2.1 hcr.1 hcr.2)⟩
  refine ⟨fun cfg tr htr => ?_, hend, fun _ => hend,
    by cases hT; exact initEnvWF_out hrun hr hc hfp hpb hρ hwf⟩
  rcases StepProc.run_cases htr with ⟨c, rfl, hbr⟩ | ⟨s, evs, rfl, -, -⟩
  · cases hT
    obtain ⟨c', tr', h', hev, -⟩ := hc.trace_sim hbr _ _ he
    exact ⟨_, tr', StepProc.run_running h', hev⟩
  · obtain ⟨ρ'', tr', h', -, hev⟩ := hend _ _ htr
    exact ⟨_, tr', h', hev⟩

end

end Cortex.LowerDynamic
