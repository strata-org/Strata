/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Core.Logic.LangDefProps
import Strata.Util.RelationsProps
import all Strata.DL.Imperative.MetaData
import all Strata.DL.Imperative.PassiveVCGen
import all Strata.Transform.PassiveVC.BoolConnectives
import all Strata.Transform.PassiveVCGenCoreProgram
import all Strata.Transform.PassiveVCGenCoreProgramProps
import all Strata.Transform.PassiveVCOverapproxSpec
public import Strata.Transform.PassiveVC.DefNames
public import Strata.Transform.PassiveVC.Gate
public import Strata.Transform.PassiveVC.TypingDefs
import Strata.Util.ExceptProps

/-! # The obligation body over-approximates a converted CFG

The CFG path of the passive VC phase: for a CFG `cfg` whose `verifyCFG p cfg` is converted
(`convert`) to the passive input `pcfg` and whose definitional obligations `defObligations`
produces, the obligation body `obligationProc` emits relates to the runs of `verifyCFG p cfg`.

A failing prefix of a run of `verifyCFG p cfg` gives a failing obligation in a store satisfying
every definition (`cfg_prefix_obligation`, through the passive simulation and the claim of the
obligation layer); the obligation body reaches that obligation's failing check
(`target_reach`) and terminates whenever the source does (`target_terminates`). The typing facts
these steps need (`CFGTyping`) follow from `CFGPreN` (`cfgTyping_of_pre`).

Key definitions: `GoodStore`, `StoreTyping`, `CFGTyping`.

Key theorems: `procObligations_cfg`, `cfg_prefix_obligation`, `cfgTyping_of_pre`, `cfgCore_at`,
`obligationProc_cfg_overapproximatesTraces`. -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen
public section

/-- **The passification CFG of a CFG body**: a successful `procPassiveCFG` on a procedure with
    the CFG body `cfg` gives the conversion of `verifyCFG p cfg` and `Naming.avoiding` of some
    names. -/
private theorem procPassiveCFG_cfg {avoid : List String} {p : Procedure}
    {r : Option (PCFG Expression × Naming)} {cfg : DetCFG} {o : Bool} (hb : p.body = .cfg cfg o)
    (h : procPassiveCFG p avoid = .ok r) :
    ∃ pcfg names, StructuredToPassiveCFG.convert (verifyCFG p cfg) = .ok pcfg ∧
      r = some (pcfg, Naming.avoiding names) := by
  unfold procPassiveCFG at h
  simp only [hb, bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · simp only [pure, Except.pure] at h
    split at h
    · cases h
    split at h
    · cases h
    rename_i pcfg hconv
    simp only [Except.ok.injEq] at h
    exact ⟨pcfg, _, by simpa [verifyCFG] using Except.mapError_ok_h' hconv, h.symm⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- **The obligations of a CFG body**: a successful `procObligations` on a procedure with the CFG
    body `cfg` converts `verifyCFG p cfg` and generates its obligations under some label keys and
    `Naming.avoiding` of some names, inlining function-typed writes and comparing inlined
    definitions up to metadata. -/
theorem procObligations_cfg {method : VcMethod} {prefixes avoid : List String} {p : Procedure}
    {vc : DefVC Expression} {cfg : DetCFG} {o : Bool} (hb : p.body = .cfg cfg o)
    (h : procObligations method prefixes p avoid = .ok vc) :
    ∃ pcfg labelKey names, StructuredToPassiveCFG.convert (verifyCFG p cfg) = .ok pcfg ∧
      defObligations method pcfg labelKey isFunctionTy (fun a b => a.beqIgnoringMetadata b) true
        (Naming.avoiding names) = .ok vc := by
  unfold procObligations at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i r hr
  obtain ⟨pcfg, names, hconv, rfl⟩ := procPassiveCFG_cfg hb hr
  exact ⟨pcfg, _, names, hconv, Except.mapError_ok_h' h⟩

/-- The label of a block of the source labels a block of its piece of `convert`. -/
private theorem piece_head {lb : String × BasicBlock String Command Expression}
    {bs : List (String × PBlock Expression)} (h : ConvPiece lb bs) : lb.1 ∈ bs.map (·.1) := by
  obtain ⟨_, -, ⟨_, -, h1⟩ | ⟨_, _, _, _, _, _, -, h2⟩⟩ := piece_cases h
  · simp [h1]
  · simp [h2]

/-- **A source of a `convert` with distinct output labels has distinct labels.** -/
private theorem convert_labels_nodup {g : DetCFG} {p' : PCFG Expression}
    (h : StructuredToPassiveCFG.convert g = .ok p') (hp : (p'.blocks.map (·.1)).Nodup) :
    (g.blocks.map (·.1)).Nodup := by
  obtain ⟨outs, ⟨hlen, hpc⟩, hpe⟩ := convert_pieces h
  obtain ⟨-, hdis⟩ := pieces_nodup (hpe ▸ hp)
  refine List.pairwise_iff_getElem.2 fun i j hi hj hij heq => ?_
  simp only [List.length_map] at hi hj
  have hi' := piece_head (hpc i hi)
  have hj' := piece_head (hpc j hj)
  simp only [List.getElem_map] at heq
  rw [heq] at hi'
  exact absurd (hdis i j (hlen ▸ hi) (hlen ▸ hj) _ hi' hj') (Nat.ne_of_lt hij)
end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Imperative.BigStep
public section

/-- An expression evaluating to a Boolean holds a value of the Boolean type. -/
private theorem evB_valueOfTy {F : Expression.Factory} {σ : SemanticStore Expression}
    {e : Expression.Expr} {b : Bool} (h : EvB F σ e b) :
    ∃ v, Expression.eval F σ e = some v ∧ HasVal.valueOfTy F v (.forAll [] .bool) := by
  refine ⟨_, h, WP.bool_valueOfTy (F := F) ?_⟩
  cases b
  · exact .inr rfl
  · exact .inl rfl

/-- The definitions `ds` in `σ`: each name holds the Boolean its expression evaluates to. -/
private theorem defs_vals {F : Expression.Factory} {σ : SemanticStore Expression}
    {ds : List (Expression.Ident × Expression.Expr)} (hs : DefsSat F σ ds)
    (hb : ∀ d ∈ ds, ∃ b, EvB F σ d.2 b) :
    ∀ d ∈ ds, ∃ v, σ d.1 = some v ∧ Expression.eval F σ d.2 = some v ∧
      HasVal.valueOfTy F v (.forAll [] .bool) := fun d hd => by
  obtain ⟨b, hb⟩ := hb d hd
  obtain ⟨v, hv, hty⟩ := evB_valueOfTy hb
  exact ⟨v, (hs d hd).trans hv, hv, hty⟩

/-- **The obligation body reaches the failure of an obligation whose facts and precondition hold
    and whose goal fails** in a store `σ` of values that types the obligation variables, gives
    every definition the Boolean its expression evaluates to, for definitions closed in order over
    the obligation variables. -/
private theorem target_reach {F : Expression.Factory}
    (hV : WellFormedSemanticEvalVar (P := Expression) F)
    (hC : WellFormedSemanticEvalExprCongr (P := Expression) F)
    {σ : SemanticStore Expression} (hσ : WellFormedStore σ F) (name : String)
    {defs : List (Expression.Ident × Expression.Expr)}
    {obs : List (DefObligation Expression)} {vars : List (Expression.Ident × Lambda.LMonoTy)}
    (hnd : (vars.map (·.1)).Nodup)
    (hcl : DefsClosed (vars.map (·.1)) defs)
    (hgcl : ∀ o ∈ obs, ∀ u, obNeeded defs o ≤ u →
      DefsClosed (vars.map (·.1) ++ (defs.take u).map (·.1)) o.goalDefs)
    (hocl : ∀ o ∈ obs, ∀ u, obNeeded defs o ≤ u → ∀ e ∈ [o.facts, o.pre, o.goal],
      ∀ y ∈ HasFvars.getFvars (P := Expression) e,
        y ∈ vars.map (·.1) ++ (defs.take u).map (·.1) ++ o.goalDefs.map (·.1))
    (htv : ∀ xt ∈ vars, ∃ v, σ xt.1 = some v ∧ HasVal.valueOfTy F v (.forAll [] xt.2))
    (hds : DefsSat F σ defs) (hdb : ∀ d ∈ defs, ∃ b, EvB F σ d.2 b)
    (hgs : ∀ o ∈ obs, DefsSat F σ o.goalDefs)
    (hgb : ∀ o ∈ obs, ∀ d ∈ o.goalDefs, ∃ b, EvB F σ d.2 b)
    {j : Nat} {o : DefObligation Expression} (hj : obs[j]? = some o)
    (hf : EvB F σ o.facts true) (hp : EvB F σ o.pre true) (hg : EvB F σ o.goal o.isCover) :
    ∃ tr, BReach F (obs.foldl (obStep name defs) ((vars.map obVarDecl).toArray, 0)).1.toList
        (fun _ => none) tr ∧
      Imperative.WP.ClaimK o.isCover
        { label := o.label, md := o.md.pushElem (.label sourceProcKey) (.msg name) } o.goal tr := by
  have ho : o ∈ obs := List.mem_of_getElem? hj
  have h0 : rstr σ [] = fun _ => none := funext fun y => by simp [rstr]
  have hD := run_decls hV vars [] hnd (fun _ _ h => nomatch h) htv
  rw [h0, List.nil_append] at hD
  refine reach_obligation hV hC hσ hcl (defs_vals hds hdb) name hD hj fun u hu => ?_
  have hgd := run_defs hV hC hσ o.goalDefs _ (hgcl o ho u hu) (defs_vals (hgs o ho) (hgb o ho))
  refine ⟨_, hgd, ?_⟩
  have hev : ∀ e ∈ [o.facts, o.pre, o.goal], Expression.eval F
      (rstr σ (vars.map (·.1) ++ (defs.take u).map (·.1) ++ o.goalDefs.map (·.1))) e =
        Expression.eval F σ e := fun e he =>
    hC e _ σ (rstr_wf hσ _) hσ fun y hy => ite_eq_left (hocl o ho u hu e he y hy)
  refine ⟨(hev _ (by simp)).trans hf, (hev _ (by simp)).trans hp, (hev _ (by simp)).trans ?_⟩
  cases h : o.isCover <;> rw [h] at hg <;> exact hg

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Imperative.BigStep
public section

/-- **The command emitting the last events of a CFG run**: a run whose trace is not empty has a
    prefix run to a block's command whose run emits a non-empty list completing the trace. -/
private theorem cfg_last_cmd {π : String → Option Procedure}
    {x z : CFGConfig String Command Expression} {t : List (Imperative.Event Expression)}
    (h : StepCFGStarE Expression (EvalCommandE π) x t z) (ht : t ≠ []) :
    ∃ g' l c cs tf ρ1 σ' em t1,
      StepCFGStarE Expression (EvalCommandE π) x t1 (.inBlock g' l (c :: cs) tf ρ1) ∧
      EvalCommandE π ρ1.factory ρ1.store c σ' em ∧ em ≠ [] ∧ t = t1 ++ em := by
  obtain rfl | ⟨t1, y, em, y', h1, h2, h3, h4⟩ := ReflTransTrace.last_emit h
  · exact absurd rfl ht
  cases h2 with
  | step_cmd hc => exact ⟨_, _, _, _, _, _, _, _, _, h1, hc, h3, h4⟩
  | _ => exact absurd rfl h3

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Imperative.BigStep
public section
section congr
variable {F : Expression.Factory} (hC : WellFormedSemanticEvalExprCongr (P := Expression) F)
  {σ σ' : SemanticStore Expression} (hσ : WellFormedStore σ F) (hσ' : WellFormedStore σ' F)
include hC hσ hσ'

/-- A command's condition evaluates alike in stores agreeing on the command's variables. -/
private theorem evB_congr {cs : List (Cmd Expression)}
    (hag : ∀ cmd ∈ cs, ∀ y ∈ Cmd.getVars cmd, σ y = σ' y) {cmd : Cmd Expression} (hm : cmd ∈ cs)
    {e : Expression.Expr} (he : ∀ y ∈ HasFvars.getFvars (P := Expression) e, y ∈ Cmd.getVars cmd)
    {b : Bool} (h : EvB F σ e b) : EvB F σ' e b :=
  (hC e σ' σ hσ' hσ fun y hy => (hag cmd hm y (he y hy)).symm).trans h

/-- Assumptions holding in `σ` hold in a store agreeing on the commands' variables. -/
private theorem assumesHold_congr {cs : List (Cmd Expression)}
    (hag : ∀ cmd ∈ cs, ∀ y ∈ Cmd.getVars cmd, σ y = σ' y) (h : AssumesHold F σ cs) :
    AssumesHold F σ' cs := fun l e md hm =>
  evB_congr hC hσ hσ' hag hm (fun _ hy => hy) (h l e md hm)

/-- A failing check fails in a store agreeing on its variables. -/
private theorem checkFails_congr {cmd : Cmd Expression}
    (hag : ∀ y ∈ Cmd.getVars cmd, σ y = σ' y) (h : CheckFails F σ cmd) : CheckFails F σ' cmd := by
  have hag' : ∀ c ∈ [cmd], ∀ y ∈ Cmd.getVars c, σ y = σ' y := fun c hc => by
    rw [List.mem_singleton.1 hc]
    exact hag
  cases cmd with
  | assert l e md => exact evB_congr hC hσ hσ' hag' List.mem_cons_self (fun _ hy => hy) h
  | cover l e md => exact evB_congr hC hσ hσ' hag' List.mem_cons_self (fun _ hy => hy) h
  | _ => exact h.elim

/-- A feasible path in `σ` is feasible in a store agreeing on the variables of every command. -/
private theorem FeasPath.congr {bm : Std.HashMap String (PBlock Expression)} {entry : String}
    (hag : ∀ l b, bm.get? l = some b → ∀ cmd ∈ b.cmds, ∀ y ∈ Cmd.getVars cmd, σ y = σ' y)
    {π : List String} {l : String} (h : FeasPath F σ bm entry π l) :
    FeasPath F σ' bm entry π l := by
  induction h with
  | nil => exact .nil
  | snoc _ hb ha hs ih => exact .snoc ih hb (assumesHold_congr hC hσ hσ' (hag _ _ hb) ha) hs
end congr
end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Imperative.BigStep Imperative.StructuredToPassiveCFG
public section

/-- **A store for the obligation body**: values only, each definition (shared and each
    obligation's own) holding the Boolean its expression evaluates to, and each variable an
    obligation reads that is no definition holding a value of the type of its annotation. -/
@[expose] def GoodStore (F : Expression.Factory) (vc : DefVC Expression)
    (σ : SemanticStore Expression) : Prop :=
  WellFormedStore σ F ∧ DefsSat F σ vc.defs ∧ (∀ o ∈ vc.obligations, DefsSat F σ o.goalDefs) ∧
    (∀ d ∈ vc.defs, ∃ b, EvB F σ d.2 b) ∧
    (∀ o ∈ vc.obligations, ∀ d ∈ o.goalDefs, ∃ b, EvB F σ d.2 b) ∧
    ∀ y t, (∃ e ∈ allExprs vc, (y, some t) ∈ Lambda.LExpr.freeVars e) → y ∉ allDefNames vc →
      ∃ v, σ y = some v ∧ HasVal.valueOfTy F v (.forAll [] t)

/-- **The typing facts on the stores a source run gives the passive CFG**: for a source path
    to `l` (`RPath`, from the store `σ0` over the factory `F`) and a run of a prefix of `l`'s
    commands, in the store `σ` read off the run's points with the defaults `dv` and the inlined
    definitions (`PCtx.inlStore`), every inlined definition has a value, and some store for the
    obligation body (`GoodStore`) agrees with `σ` outside the definition names and gives every
    condition of the passive CFG a Boolean (`CondBool`). -/
@[expose] def StoreTyping (c : PCtx) (vc : DefVC Expression) (F : Expression.Factory)
    (σ0 : SemanticStore Expression) (dv : Expression.Ident → Expression.Val) : Prop :=
  ∀ (π : List String) (l : String) (σs : SemanticStore Expression)
    (tr : List (Imperative.Event Expression))
    (pts : List (IncMap Expression × SemanticStore Expression))
    (bl : PBlock Expression) (pre post : List (Cmd Expression)) (σs' : SemanticStore Expression)
    (evs : List (Imperative.Event Expression))
    (pts2 : List (IncMap Expression × SemanticStore Expression)),
    RPath c F σ0 π l σs tr pts → c.blocks.get? l = some bl → bl.cmds = pre ++ post →
    PRun F c.nm c.tys c.inline (c.entryAt l).2.2.1 (c.entryAt l).1 σs pre σs' evs pts2 →
    (∀ q ∈ c.fin.inlined.toList,
      (Expression.eval F (c.inlStore F (ptStore c.nm (pts ++ pts2) dv)) q.2).isSome) ∧
    ∃ σ', GoodStore F vc σ' ∧
      (∀ y, y ∉ allDefNames vc → σ' y = c.inlStore F (ptStore c.nm (pts ++ pts2) dv) y) ∧
      ∀ l' b', c.pcfg.blockMap.get? l' = some b' → ∀ cmd ∈ b'.cmds, CondBool F σ' cmd

/-- A run of a CFG emitting events starts by fetching its entry, which therefore labels a
    block. -/
private theorem entry_mem_of_run {π : String → Option Procedure} {g : DetCFG}
    {ρ : Imperative.Env Expression} {t : List (Imperative.Event Expression)}
    {z : CFGConfig String Command Expression}
    (h : StepCFGStarE Expression (EvalCommandE π) (.atBlock g g.entry ρ) t z) (ht : t ≠ []) :
    g.entry ∈ g.blocks.map (·.1) := by
  cases h with
  | refl => exact absurd rfl ht
  | step _ _ _ _ _ hs _ =>
    cases hs with
    | fetch hl =>
      obtain ⟨l₁, l₂, hsplit, -⟩ := List.lookup_eq_some_iff.1 hl
      exact List.mem_map.2 ⟨_, hsplit ▸ List.mem_append_right _ List.mem_cons_self, rfl⟩

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Imperative.BigStep Imperative.StructuredToPassiveCFG
public section

/-- The metadata `withVarsAt` builds extends the given metadata. -/
private theorem withVarsAt_ext (nm : Naming) (m : IncMap Expression) (md : MetaData Expression) :
    ∃ ext, withVarsAt nm m md = md ++ ext := by
  unfold withVarsAt
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  generalize m.byVar.toList = L
  induction L generalizing md with
  | nil => exact ⟨#[], by simp⟩
  | cons x L ih =>
    obtain ⟨ext, he⟩ := ih (md.pushElem _ _)
    exact ⟨_, by
      rw [List.foldl_cons, he, MetaData.pushElem, Array.push_eq_append, Array.append_assoc]⟩

/-- The comparison of inlined definitions `procObligations` uses. -/
abbrev beqIM : Expression.Expr → Expression.Expr → Bool := fun a b => a.beqIgnoringMetadata b

section prefixClaim
variable {g : DetCFG} {pcfg : PCFG Expression} (hconv : convert g = .ok pcfg)
  {method : VcMethod} {lk : String → String} {names : List String} {vc : DefVC Expression}
  (hdo : defObligations method pcfg lk isFunctionTy beqIM true (Naming.avoiding names) = .ok vc)
  (hcl : ∀ lb ∈ g.blocks, ∀ t ∈ lb.2.transfer.targets, t ∈ g.blocks.map (·.1))
  (hddr : DeclsDominateReads g)
  {ρ₀ : Imperative.Env Expression} (hW : WellFormedSemanticEval (P := Expression) ρ₀.factory)
  (hσ0 : WellFormedStore ρ₀.store ρ₀.factory) (hBC : BoolConnectivesResolved ρ₀.factory)
  {dv : Expression.Ident → Expression.Val} (hdv : ∀ x, HasVal.value ρ₀.factory (dv x))
  (hst : StoreTyping (PCtx.ofSplit pcfg isFunctionTy beqIM true (Naming.avoiding names)) vc
    ρ₀.factory ρ₀.store dv)
include hconv hdo hcl hddr hW hσ0 hBC hdv hst

/-- **A failing prefix of the source has a failing obligation**: for a run of `g` from `ρ₀`
    whose trace ends in a failing check of kind `k` and id `a`, every assumption before it
    holding, some obligation of the kind of the check, with its label and its metadata followed
    by some entries, has true facts and precondition and a failing goal in some store for the
    obligation body. -/
theorem cfg_prefix_obligation {π : String → Option Procedure}
    {trace : List (Imperative.Event Expression)} {cfg' : CFGConfig String Command Expression}
    (hrun : StepCFGStarE Expression (EvalCommandE π) (.atBlock g g.entry ρ₀) trace cfg')
    {k : Bool} {a : AssertId Expression} {e : Expression.Expr} (hk : WP.ClaimK k a e trace) :
    ∃ (j : Nat) (o : DefObligation Expression) (ext : MetaData Expression)
      (σ' : SemanticStore Expression), vc.obligations[j]? = some o ∧ o.isCover = k ∧
      o.label = a.label ∧ o.md = a.md ++ ext ∧ GoodStore ρ₀.factory vc σ' ∧
      EvB ρ₀.factory σ' o.facts true ∧ EvB ρ₀.factory σ' o.pre true ∧
      EvB ρ₀.factory σ' o.goal o.isCover := by
  obtain ⟨evs, a', htr, hAH, hFA, -⟩ := hk
  have hne : trace ≠ [] := by simp [htr]
  have hent := entry_mem_of_run hrun hne
  let c := PCtx.ofSplit pcfg isFunctionTy beqIM true (Naming.avoiding names)
  obtain ⟨pq, hpq, -⟩ := defObligations_claim hdo
  have hpn := nodup_of_repeatedLabel (passifyWith_ok hpq).1
  have hnd := convert_labels_nodup hconv hpn
  obtain ⟨hpe, -, -, hlab, hsucc⟩ := convert_ok hconv hnd
  have hcl' := hsucc hcl
  have hent' : pcfg.entry ∈ pcfg.blocks.map (·.1) := hpe ▸ hlab _ hent
  obtain ⟨g', l, c0, cs, tf, ρ1, σ', em, t1, h1, hc, hem, ht1⟩ := cfg_last_cmd hrun hne
  have hL := liftInv_star hconv hnd isFunctionTy beqIM true (Naming.avoiding names) π hW.bool
    ρ₀.store h1 (liftInv_init hconv hnd isFunctionTy beqIM true (Naming.avoiding names) ρ₀)
  obtain ⟨rfl, hF, πq, σ1, t1', trq, pts, b0, b, pre, post, t2, pts2, ht, hp, hA, hQ, -, hcm,
    hcs, hr⟩ := hL
  obtain ⟨c', post', rfl, rfl, -⟩ := cmdExtsToCmds_cons hcs
  have hc' := evalCommandE_cmd hc rfl
  rw [hF] at hc'
  obtain ⟨pts2', hr'⟩ := hr.snoc hc'
  obtain ⟨em0, x, rfl⟩ := (List.eq_nil_or_concat em).resolve_left hem
  rw [List.nil_append] at ht
  rw [htr, List.concat_eq_append, ht] at ht1
  have ht1' : evs ++ [if k then .cover a' else .assert a'] = (t1' ++ (t2 ++ em0)) ++ [x] := by
    rw [ht1]
    simp only [List.append_assoc]
  obtain ⟨hevs, hx⟩ := List.append_inj' ht1' rfl
  cases List.singleton_inj.1 hx
  have hsplit : b.cmds = (pre ++ [c']) ++ post' := by simp [hcm]
  have hr2 : PRun ρ₀.factory c.nm c.tys c.inline (c.entryAt l).2.2.1 (c.entryAt l).1 σ1
      (pre ++ [c']) σ' ((t2 ++ em0) ++ [if k then .cover a' else .assert a']) pts2' := by
    simpa only [List.append_assoc, List.concat_eq_append] using hr'
  have ha : Trace.AssumptionsHold Expression BigStep.evalInterp () (trq ++ (t2 ++ em0)) :=
    hA.assumptionsHold (hevs ▸ hAH)
  have hf : EventFails (if k then .cover a' else .assert a') := by
    cases k
    · exact hFA.2.2.2
    · exact hFA.2.2.2
  have hO := passifyWith_orderFacts hpq hcl' hent'
  obtain ⟨hone, hnot, hrd⟩ := ddr_transport hconv hnd hcl hent hddr rfl hO
  obtain ⟨T, -, -, h3, -⟩ := split_outerInv hpn
  have hnc := PCtx.ofSplit_hnc pcfg isFunctionTy beqIM true (Naming.avoiding names) h3
    (split_noCritical pcfg)
  have hpred := PCtx.ofSplit_hpred pcfg isFunctionTy beqIM true (Naming.avoiding names)
  have hinj : ∀ (x : Expression.Ident) n y k, incarnate (P := Expression) (Naming.avoiding names)
      x n = incarnate (P := Expression) (Naming.avoiding names) y k → x = y ∧ n = k :=
    fun _ _ _ _ h => incarnate_inj names h
  obtain ⟨htyp, σ'', hgood, hag, hcb⟩ := hst _ _ _ _ _ _ _ _ _ _ _ hp hQ.2.1 hsplit hr2
  obtain ⟨hfeas, hblk, cs₁, c'', cs₂, ma, hpb, hAH1, hCF, himg⟩ := RPath.passive_claim _ hO
    hW.var hpred hinj hone hnot hrd (fun _ _ _ h => eval_of_beqIgnoringMetadata h) hnc hp hσ0
    hQ.2.1 hsplit hr2 ha hf dv hdv htyp
  have hσ := (hp.inlStage _ hO hpred hinj hσ0 hQ.2.1 hsplit hr2 dv hdv).1
  obtain ⟨pq', hpq', hG⟩ := defObligations_claim_closed hdo hcl' hent'
  obtain rfl : pq = pq' := Except.ok.inj (hpq.symm.trans hpq')
  have hcfg : pq.cfg = c.pcfg := passifyWith_cfg hpq
  obtain ⟨pq2, hpq2, hinc, -, hdni, -⟩ := defObligations_names hdo
  obtain rfl : pq = pq2 := Except.ok.inj (hpq.symm.trans hpq2)
  rw [hcfg] at hinc hG
  have hagr : ∀ l b, (PCtx.pcfg _).blockMap.get? l = some b → ∀ cmd ∈ b.cmds,
      ∀ y ∈ Cmd.getVars cmd, _ = σ'' y := fun l b hb cmd hm y hy =>
    (hag y fun hd => hdni y hd (hinc l b hb cmd hm y hy)).symm
  have hσ'' := hgood.1
  have hfeas' := FeasPath.congr hW.exprCongr hσ hσ'' hagr hfeas
  obtain ⟨⟨l2, bx⟩, hx, hl2⟩ := List.mem_map.1 (hlab l (List.mem_map_of_mem (f := (·.1)) hQ.1))
  cases hl2
  have hcb' : ∀ l ∈ pq.order, ∀ cm ∈ cmdsOf c.pcfg.blockMap l, CondBool ρ₀.factory σ'' cm :=
    fun l _ cm hm => by
      unfold cmdsOf at hm
      rcases h : c.pcfg.blockMap.get? l with _ | b <;> rw [h] at hm
      · exact absurd hm List.not_mem_nil
      · exact hcb l b h cm hm
  have hag1 := hagr _ _ hblk
  obtain ⟨j, o, hj, hob, hof, hop, hog⟩ := hG hW.var hσ'' hBC hcb' hgood.2.1 hgood.2.2.1 (_, bx)
    hx _ hblk _ hfeas' cs₁ c'' cs₂ hpb
    (assumesHold_congr hW.exprCongr hσ hσ'' (fun cm hm => hag1 cm (by simp [hpb, hm])) hAH1)
    (checkFails_congr hW.exprCongr hσ hσ'' (hag1 c'' (by simp [hpb])) hCF)
  cases k
  · obtain ⟨e', rfl⟩ := himg
    obtain ⟨hl, hm, -⟩ := hFA
    obtain ⟨ext, hext⟩ := withVarsAt_ext (Naming.avoiding names) ma a'.metadata
    exact ⟨j, o, ext, σ'', hj, hob.2.2, hob.1.trans hl, hob.2.1.trans (hext.trans (hm ▸ rfl)),
      hgood, hof, hop, hog⟩
  · obtain ⟨e', rfl⟩ := himg
    obtain ⟨hl, hm, -⟩ := hFA
    obtain ⟨ext, hext⟩ := withVarsAt_ext (Naming.avoiding names) ma a'.metadata
    exact ⟨j, o, ext, σ'', hj, hob.2.2, hob.1.trans hl, hob.2.1.trans (hext.trans (hm ▸ rfl)),
      hgood, hof, hop, hog⟩

end prefixClaim
end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Imperative.BigStep Imperative.StructuredToPassiveCFG
public section

/-- A run of a CFG that terminates starts by fetching its entry, which therefore labels a
    block. -/
private theorem entry_mem_of_terminal {π : String → Option Procedure} {g : DetCFG}
    {ρ ρ' : Imperative.Env Expression} {t : List (Imperative.Event Expression)}
    (h : StepCFGStarE Expression (EvalCommandE π) (.atBlock g g.entry ρ) t (.terminal ρ')) :
    g.entry ∈ g.blocks.map (·.1) := by
  cases h with
  | step _ _ _ _ _ hs _ =>
    cases hs with
    | fetch hl =>
      obtain ⟨l₁, l₂, hsplit, -⟩ := List.lookup_eq_some_iff.1 hl
      exact List.mem_map.2 ⟨_, hsplit ▸ List.mem_append_right _ List.mem_cons_self, rfl⟩

/-- **The obligation body terminates** from the empty store, in a store of values that types
    the obligation variables and gives every shared definition the Boolean its expression
    evaluates to, for shared definitions closed in order over the obligation variables: it
    declares the variables, defines the shared definitions and skips every arm. -/
private theorem target_terminates {F : Expression.Factory}
    (hV : WellFormedSemanticEvalVar (P := Expression) F)
    (hC : WellFormedSemanticEvalExprCongr (P := Expression) F)
    {σ : SemanticStore Expression} (hσ : WellFormedStore σ F) (name : String)
    {defs : List (Expression.Ident × Expression.Expr)}
    {obs : List (DefObligation Expression)} {vars : List (Expression.Ident × Lambda.LMonoTy)}
    (hnd : (vars.map (·.1)).Nodup) (hcl : DefsClosed (vars.map (·.1)) defs)
    (htv : ∀ xt ∈ vars, ∃ v, σ xt.1 = some v ∧ HasVal.valueOfTy F v (.forAll [] xt.2))
    (hds : DefsSat F σ defs) (hdb : ∀ d ∈ defs, ∃ b, EvB F σ d.2 b) :
    ∃ σf, BRun F (obs.foldl (obStep name defs) ((vars.map obVarDecl).toArray, 0)).1.toList
      (fun _ => none) [] (.normal σf) := by
  have h0 : rstr σ [] = fun _ => none := funext fun y => by simp [rstr]
  have hD := run_decls hV vars [] hnd (fun _ _ h => nomatch h) htv
  rw [h0, List.nil_append] at hD
  obtain ⟨Z, hZ, hrun⟩ := foldl_obStep_run hV hC hσ hcl (defs_vals hds hdb) name
    (vars.map obVarDecl) obs ((vars.map obVarDecl).toArray, 0) ⟨[], by simp, by simpa using
      BRun.nil⟩
  rw [hZ]
  exact ⟨_, by simpa using brun_append hD hrun⟩

section terminal
variable {g : DetCFG} {pcfg : PCFG Expression} (hconv : convert g = .ok pcfg)
  {method : VcMethod} {lk : String → String} {names : List String} {vc : DefVC Expression}
  (hdo : defObligations method pcfg lk isFunctionTy beqIM true (Naming.avoiding names) = .ok vc)
  {ρ₀ : Imperative.Env Expression} (hW : WellFormedSemanticEval (P := Expression) ρ₀.factory)
  {dv : Expression.Ident → Expression.Val}
  (hst : StoreTyping (PCtx.ofSplit pcfg isFunctionTy beqIM true (Naming.avoiding names)) vc
    ρ₀.factory ρ₀.store dv)
include hconv hdo hW hst

/-- **A terminating source run gives a store for the obligation body** (`GoodStore`). -/
private theorem cfg_terminal_store {π : String → Option Procedure}
    {trace : List (Imperative.Event Expression)} {ρ' : Imperative.Env Expression}
    (hrun : StepCFGStarE Expression (EvalCommandE π) (.atBlock g g.entry ρ₀) trace
      (.terminal ρ')) :
    ∃ σ', GoodStore ρ₀.factory vc σ' := by
  obtain ⟨pq, hpq, -⟩ := defObligations_claim hdo
  have hnd := convert_labels_nodup hconv (nodup_of_repeatedLabel (passifyWith_ok hpq).1)
  obtain ⟨πq, l, σ1, t1, trq, pts, b, t2, pts2, -, hp, -, hb, -, hr⟩ :=
    liftInv_star hconv hnd isFunctionTy beqIM true (Naming.avoiding names) π hW.bool ρ₀.store hrun
      (liftInv_init hconv hnd isFunctionTy beqIM true (Naming.avoiding names) ρ₀)
  obtain ⟨-, σ', hgood, -⟩ := hst _ _ _ _ _ _ _ [] _ _ _ hp hb (List.append_nil _).symm hr
  exact ⟨σ', hgood⟩
end terminal

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Imperative.BigStep Imperative.StructuredToPassiveCFG
  Imperative.Specification Imperative.Specification.Transform Core.Logic
public section

/-- Definitions with distinct names outside `A`, each reading names of `A` and earlier
    definitions, are closed in order over `A`. -/
private theorem defsClosed_of_get :
    ∀ (A : List Expression.Ident) (ds : List (Expression.Ident × Expression.Expr)),
    (ds.map (·.1)).Nodup → (∀ d ∈ ds, d.1 ∉ A) →
    (∀ i d, ds[i]? = some d → ∀ y ∈ HasFvars.getFvars (P := Expression) d.2,
      y ∈ A ∨ y ∈ (ds.take i).map (·.1)) → DefsClosed A ds
  | _, [], _, _, _ => trivial
  | A, d :: ds, hnd, hA, hr => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    refine ⟨fun y hy => (hr 0 d rfl y hy).resolve_right (by simp), hA d List.mem_cons_self,
      defsClosed_of_get _ ds hnd.2 (fun d' hd' => ?_) fun i d' hi y hy => ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨hA d' (List.mem_cons_of_mem _ hd'), fun h => hnd.1 (h ▸ List.mem_map_of_mem hd')⟩
    · rcases hr (i + 1) d' hi y hy with h | h
      · exact .inl (List.mem_append_left _ h)
      · simp only [List.take_succ_cons, List.map_cons, List.mem_cons] at h
        rcases h with rfl | h
        · exact .inl (List.mem_append_right _ (List.mem_singleton_self _))
        · exact .inr h

/-- Two failure claims on one trace are on its last event: the same kind, label, metadata and
    condition. -/
theorem claimK_unique {k k' : Bool} {a a' : AssertId Expression} {e e' : Expression.Expr}
    {t : List (Imperative.Event Expression)} (h : WP.ClaimK k a e t) (h' : WP.ClaimK k' a' e' t) :
    k' = k ∧ a' = a ∧ e' = e := by
  obtain ⟨evs, b, rfl, -, hF, -⟩ := h
  obtain ⟨evs', b', heq, -, hF', -⟩ := h'
  obtain ⟨-, he⟩ := List.append_inj' heq rfl
  cases k <;> cases k' <;> simp only [Bool.false_eq_true, ↓reduceIte, List.cons.injEq,
    reduceCtorEq, Event.assert.injEq, Event.cover.injEq, and_true, FailsAt] at he hF hF' ⊢
  all_goals
    subst he
    obtain ⟨l1, m1, e1, -⟩ := hF
    obtain ⟨l2, m2, e2, -⟩ := hF'
    cases a
    cases a'
    simp only [AssertId.mk.injEq] at *
    grind

/-- **The typing facts the CFG path needs**, for the conversion `pcfg` of `verifyCFG p cfg` and
    its definitional obligations `vc` under `Naming.avoiding names`:
    * the annotations of each variable an obligation reads that is no definition agree;
    * from every entry `ρ₀` satisfying the source gate whose factory resolves the Boolean
      connectives: each such variable's annotated type has a value, and for some values
      `dv` the stores a source run gives the passive CFG have the typing facts of
      `StoreTyping`. -/
@[expose] def CFGTyping (params : Core.Logic.InitEnvWFParams) (p : Procedure) (cfg : DetCFG)
    (pcfg : PCFG Expression) (names : List String) (vc : DefVC Expression) : Prop :=
  (∀ e ∈ allExprs vc, ∀ e' ∈ allExprs vc, ∀ y t t', (y, some t) ∈ Lambda.LExpr.freeVars e →
    (y, some t') ∈ Lambda.LExpr.freeVars e' → y ∉ allDefNames vc → t = t') ∧
  ∀ ρ₀ : Imperative.Env Expression, Core.Logic.CFGInitEnvWF params (verifyCFG p cfg) ρ₀ →
    BoolConnectivesResolved ρ₀.factory →
    (∀ y t, (∃ e ∈ allExprs vc, (y, some t) ∈ Lambda.LExpr.freeVars e) → y ∉ allDefNames vc →
      ∃ v, HasVal.valueOfTy ρ₀.factory v (.forAll [] t)) ∧
    ∃ dv : Expression.Ident → Expression.Val, (∀ x, HasVal.value ρ₀.factory (dv x)) ∧
      StoreTyping (PCtx.ofSplit pcfg isFunctionTy beqIM true (Naming.avoiding names)) vc
        ρ₀.factory ρ₀.store dv

/-- **The closure facts of the obligation body**: from the names and dependency order of the
    definitional obligations (`defObligations_names`) and the obligation variables
    (`obligationVars_spec`), the definitions are closed in order over the obligation
    variables, each obligation's own definitions over the variables and the shared definitions it
    needs, its facts, precondition and goal over those and its own definitions, and every
    annotation agrees with the declared type, when the annotations of each variable agree. -/
private theorem obligation_closure {method : VcMethod} {pcfg : PCFG Expression}
    {lk : String → String} {names : List String} {vc : DefVC Expression}
    (hdo : defObligations method pcfg lk isFunctionTy beqIM true (Naming.avoiding names) = .ok vc)
    {name : String} {vars : List (Expression.Ident × Lambda.LMonoTy)}
    (hvars : obligationVars name (allDefNames vc) (allExprs vc) = .ok vars) :
    (vars.map (·.1)).Nodup ∧ DefsClosed (vars.map (·.1)) vc.defs ∧
    (∀ o ∈ vc.obligations, ∀ u, obNeeded vc.defs o ≤ u →
      DefsClosed (vars.map (·.1) ++ (vc.defs.take u).map (·.1)) o.goalDefs) ∧
    (∀ o ∈ vc.obligations, ∀ u, obNeeded vc.defs o ≤ u → ∀ e ∈ [o.facts, o.pre, o.goal],
      ∀ y ∈ HasFvars.getFvars (P := Expression) e,
        y ∈ vars.map (·.1) ++ (vc.defs.take u).map (·.1) ++ o.goalDefs.map (·.1)) ∧
    (∀ xt ∈ vars, (∃ e ∈ allExprs vc, (xt.1, some xt.2) ∈ Lambda.LExpr.freeVars e) ∧
      xt.1 ∉ allDefNames vc) ∧
    ((∀ e ∈ allExprs vc, ∀ e' ∈ allExprs vc, ∀ y t t', (y, some t) ∈ Lambda.LExpr.freeVars e →
      (y, some t') ∈ Lambda.LExpr.freeVars e' → y ∉ allDefNames vc → t = t') →
      ∀ e ∈ allExprs vc, ∀ y t, (y, some t) ∈ Lambda.LExpr.freeVars e →
        (y, t) ∈ vars ∨ (y ∈ allDefNames vc ∧ t = .bool)) := by
  obtain ⟨-, -, -, hdnd, hdni, hdord, hobs, hbool⟩ := defObligations_names hdo
  obtain ⟨hvnd, hvdis, hvcov, hvann⟩ := obligationVars_spec hvars
  have hV : ∀ e ∈ allExprs vc, ∀ y ∈ HasFvars.getFvars (P := Expression) e,
      IsInc (Naming.avoiding names) y → y ∈ vars.map (·.1) := fun e he y hy hi =>
    (hvcov e he y hy).resolve_left fun hd => hdni y hd hi
  have hnV : ∀ y ∈ allDefNames vc, y ∉ vars.map (·.1) := fun y hy hv => hvdis y hv hy
  have hdE : ∀ d ∈ vc.defs, d.2 ∈ allExprs vc := fun d hd =>
    List.mem_append_left _ (List.mem_map_of_mem hd)
  have hgE : ∀ o ∈ vc.obligations, ∀ e ∈ o.goalDefs.map (·.2) ++ [o.facts, o.pre, o.goal],
      e ∈ allExprs vc := fun o ho e he => List.mem_append_right _ (List.mem_flatMap.2 ⟨o, ho, he⟩)
  have hdN : ∀ d ∈ vc.defs, d.1 ∈ allDefNames vc := fun d hd =>
    List.mem_append_left _ (List.mem_map_of_mem hd)
  have hgN : ∀ o ∈ vc.obligations, ∀ d ∈ o.goalDefs, d.1 ∈ allDefNames vc := fun o ho d hd =>
    List.mem_append_right _ (List.mem_flatMap.2 ⟨o, ho, List.mem_map_of_mem hd⟩)
  obtain ⟨hnd1, hnd2, hdis⟩ := List.nodup_append.1 hdnd
  have hnd3 : ∀ o ∈ vc.obligations, (o.goalDefs.map (·.1)).Nodup := fun o ho =>
    List.Nodup.sublist (List.sublist_flatten_of_mem
      (List.mem_map_of_mem (f := fun o => o.goalDefs.map (·.1)) ho)) hnd2
  have htake : ∀ {o u y}, obNeeded vc.defs o ≤ u → ∀ e ∈ o.facts :: o.pre :: o.goal ::
      o.goalDefs.map (·.2), y ∈ HasFvars.getFvars (P := Expression) e → y ∈ vc.defs.map (·.1) →
      y ∈ (vc.defs.take u).map (·.1) := fun {o u y} hu e he hy hm => by
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
    rw [List.map_take]
    exact List.mem_of_getElem? ((List.getElem?_take_of_lt
      (Nat.lt_of_lt_of_le (lt_obNeeded hnd1 he hy hj) hu)).trans hj)
  have hgdN : ∀ o ∈ vc.obligations, ∀ u, ∀ d ∈ o.goalDefs,
      d.1 ∉ vars.map (·.1) ++ (vc.defs.take u).map (·.1) := fun o ho u d hd hm => by
    rcases List.mem_append.1 hm with h | h
    · exact hnV _ (hgN o ho d hd) h
    · exact hdis _ (List.mem_of_mem_take (by rwa [List.map_take] at h)) _
        (List.mem_flatMap.2 ⟨o, ho, List.mem_map_of_mem hd⟩) rfl
  refine ⟨hvnd, defsClosed_of_get _ _ hnd1 (fun d hd => hnV _ (hdN d hd))
    fun i d hi y hy => (hdord i d hi y hy).imp_left
      (hV _ (hdE d (List.mem_of_getElem? hi)) y hy), fun o ho u hu => ?_,
    fun o ho u hu e he y hy => ?_, fun xt hxt => ⟨hvann xt hxt, hvdis _ (List.mem_map_of_mem hxt)⟩,
    fun hc e he y t ht => ?_⟩
  · refine defsClosed_of_get _ _ (hnd3 o ho) (hgdN o ho u) fun i d hi y hy => ?_
    have hdm := List.mem_of_getElem? hi
    rcases (hobs o ho).1 i d hi y hy with h | h | h
    · exact .inl (List.mem_append_left _ (hV _ (hgE o ho _ (List.mem_append_left _
        (List.mem_map_of_mem hdm))) y hy h))
    · exact .inr h
    · exact .inl (List.mem_append_right _ (htake hu _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hdm)))) hy h))
  · rcases (hobs o ho).2 e he y hy with h | h | h
    · exact List.mem_append_left _ (List.mem_append_left _
        (hV _ (hgE o ho _ (List.mem_append_right _ he)) y hy h))
    · exact List.mem_append_right _ h
    · refine List.mem_append_left _ (List.mem_append_right _ (htake hu e ?_ hy h))
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp
  · by_cases hd : y ∈ allDefNames vc
    · exact .inr ⟨hd, Option.some.inj (hbool e he y _ ht hd)⟩
    · obtain ⟨⟨y', t'⟩, hm, rfl⟩ := List.mem_map.1 ((hvcov e he y
        (mem_getFvars_iff.2 ⟨_, ht⟩)).resolve_left hd)
      obtain ⟨e', he', ht'⟩ := hvann _ hm
      exact .inl (hc e he e' he' _ t t' ht ht' hd ▸ hm)

end
end Core.PassiveVC

/-! Typing of the passive CFG: the typing facts of the CFG path (`CFGTyping`) from the
source's `CFGPre`. -/

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Imperative.StructuredToPassiveCFG Lambda
public section

/-- Every free variable of an expression of the obligations is an incarnation or a definition
    name. -/
private theorem allExprs_fvars {method : VcMethod} {p : PCFG Expression}
    {labelKey : String → String} {inline : Expression.Ty → Bool}
    {sameDef : Expression.Expr → Expression.Expr → Bool}
    {names : List String} {vc : DefVC Expression}
    (h : defObligations method p labelKey inline sameDef true (Naming.avoiding names) = .ok vc) :
    ∀ e ∈ allExprs vc, ∀ z ∈ HasFvars.getFvars (P := Expression) e,
      IsInc (Naming.avoiding names) z ∨ z ∈ allDefNames vc := by
  obtain ⟨-, -, -, -, -, hd, ho, -⟩ := defObligations_names h
  have hdN : ∀ y ∈ vc.defs.map (·.1), y ∈ allDefNames vc := fun y hy =>
    List.mem_append_left _ hy
  intro e he z hz
  rcases List.mem_append.1 he with he | he
  · obtain ⟨d, hdm, rfl⟩ := List.mem_map.1 he
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hdm
    exact (hd i d hi z hz).imp_right fun h => hdN z (List.map_subset _ (List.take_subset _ _) h)
  · obtain ⟨o, hom, he⟩ := List.mem_flatMap.1 he
    have hgN : ∀ y ∈ o.goalDefs.map (·.1), y ∈ allDefNames vc := fun y hy =>
      List.mem_append_right _ (List.mem_flatMap.2 ⟨o, hom, hy⟩)
    obtain ⟨hg, hf⟩ := ho o hom
    rcases List.mem_append.1 he with he | he
    · obtain ⟨d, hdm, rfl⟩ := List.mem_map.1 he
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hdm
      rcases hg i d hi z hz with h | h | h
      · exact .inl h
      · exact .inr (hgN z (List.map_subset _ (List.take_subset _ _) h))
      · exact .inr (hdN z h)
    · rcases hf e he z hz with h | h | h
      · exact .inl h
      · exact .inr (hgN z h)
      · exact .inr (hdN z h)

/-- **The typing facts of the CFG path** (`CFGTyping`): when `verifyCFG p cfg` satisfies `CFGPreN`
    (`CFGPre` with bare Boolean branch guards allowed),
    converts to `pcfg`, and `defObligations` succeeds on `pcfg` under `Naming.avoiding names`.
    The annotation of every incarnation an obligation reads is its variable's type, and every
    definition is a typed Boolean; source runs keep their stores typed (`RPath.tyStore`), and
    the entry gate gives the defaults their types. -/
theorem cfgTyping_of_pre (params : Core.Logic.InitEnvWFParams) (method : VcMethod)
    (p : Procedure) (cfg : DetCFG) (hpre : CFGPreN (verifyCFG p cfg)) (pcfg : PCFG Expression)
    (lk : String → String) (names : List String) (vc : DefVC Expression)
    (hconv : convert (verifyCFG p cfg) = .ok pcfg)
    (hdo : defObligations method pcfg lk isFunctionTy beqIM true (Naming.avoiding names) =
      .ok vc) :
    CFGTyping params p cfg pcfg names vc := by
  obtain ⟨hrd, ⟨Γ, hty⟩, -, -⟩ := hpre
  obtain ⟨pq, hpq, -⟩ := defObligations_ok hdo
  have hinj : ∀ (x : Expression.Ident) n y k,
      incarnate (P := Expression) (Naming.avoiding names) x n =
        incarnate (P := Expression) (Naming.avoiding names) y k → x = y ∧ n = k :=
    fun _ _ _ _ he => incarnate_inj names he
  have hnd := nodup_of_repeatedLabel (passifyWith_ok hpq).1
  obtain ⟨hbt, hdef⟩ := ofSplit_blocksSrc hconv hnd hty hrd isFunctionTy beqIM true
    (Naming.avoiding names)
  obtain ⟨c, hc⟩ : ∃ c, c = PCtx.ofSplit pcfg isFunctionTy beqIM true (Naming.avoiding names) :=
    ⟨_, rfl⟩
  obtain ⟨D, k, hD1, hD2, hD3, hD4⟩ := defObligations_typed hdo hinj hbt
  rw [← hc] at hbt hdef hD1 hD4
  have hcm : c.nm = Naming.avoiding names := hc ▸ rfl
  have hfv := allExprs_fvars hdo
  obtain ⟨-, -, -, -, hnI, -⟩ := defObligations_names hdo
  -- Every expression of the obligations is a typed Boolean over the typed incarnations and the
  -- definitions.
  have hall : ∀ e ∈ allExprs vc,
      PTB (Naming.avoiding names) c.tys ((vc.defs ++ D).map (·.1)) e := by
    intro e he
    have hd : ∀ d ∈ vc.defs ++ D, PTB (Naming.avoiding names) c.tys
        ((vc.defs ++ D).map (·.1)) d.2 := fun d hd => by simpa using hD1.ptb d hd
    rcases List.mem_append.1 he with he | he
    · obtain ⟨d, hdm, rfl⟩ := List.mem_map.1 he
      exact hd d (List.mem_append_left _ hdm)
    · obtain ⟨o, hom, he⟩ := List.mem_flatMap.1 he
      rcases List.mem_append.1 he with he | he
      · obtain ⟨d, hdm, rfl⟩ := List.mem_map.1 he
        exact hd d (hD3 o hom d hdm)
      · exact hD4 o hom e he
  -- A definition name is no incarnation.
  have hDn : ∀ y ∈ (vc.defs ++ D).map (·.1), ¬ IsInc (Naming.avoiding names) y := by
    intro y hy ⟨x, n, hxn⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
    obtain ⟨t, j, h1, -, h3, -⟩ := hD2 d hd
    exact vcDefName_not_inc names t h3 j ⟨x, n, h1.symm.trans hxn⟩
  -- The annotation of a variable that is no definition name is its type as an incarnation.
  have hann : ∀ e ∈ allExprs vc, ∀ y t, (y, some t) ∈ LExpr.freeVars e → y ∉ allDefNames vc →
      ∃ x n, y = incarnate (P := Expression) (Naming.avoiding names) x n ∧ TyOf c.tys x t := by
    intro e he y t hy hyD
    rcases (hall e he).2 y t hy with h | ⟨hyB, -⟩
    · exact h
    · rcases hfv e he y (mem_getFvars_iff.2 ⟨_, hy⟩) with hi | hi
      · exact absurd hi (hDn y hyB)
      · exact absurd hi hyD
  refine ⟨fun e he e' he' y t t' hy hy' hyD => ?_, fun ρ₀ hwf hBC => ?_⟩
  · obtain ⟨x, n, rfl, hx⟩ := hann e he y t hy hyD
    obtain ⟨x', n', he2, hx'⟩ := hann e' he' _ t' hy' hyD
    obtain ⟨rfl, -⟩ := hinj _ _ _ _ he2
    exact hx.det hx'
  obtain ⟨dv, hdvv, hst⟩ := cfg_passive_typing hconv hty hrd hpq
    (F := ρ₀.factory) (σ0 := ρ₀.store) hwf.defsUndefined hwf.initTypesInhabited
  rw [← hc] at hst
  refine ⟨fun y t ⟨e, he, hy⟩ hyD => ?_, dv, hdvv, ?_⟩
  · obtain ⟨x, n, -, hx⟩ := hann e he y t hy hyD
    obtain ⟨-, ty, hty', hm⟩ := hdef x t hx
    obtain ⟨v, hv⟩ := hwf.initTypesInhabited ty hty'
    exact ⟨v, valueOfTy_mono hm hv⟩
  intro π l σs tr pts bl pre post σs' evs pts2 hr hbl hsplit hpr
  rw [← hc] at hr hbl hpr ⊢
  obtain ⟨hT, hinl, -⟩ := hst hr hbl hsplit hpr
  refine ⟨hinl, ?_⟩
  -- The store of the obligation body: the definitions evaluated in order, kept at their names
  -- only.
  have hσ : WellFormedStore (c.inlStore ρ₀.factory (ptStore c.nm (pts ++ pts2) dv)) ρ₀.factory := by
    obtain ⟨-, h1⟩ := hr.wf hwf.storeWellDefined
    refine c.inlStore_wf (ptStore_wf (fun q hq => ?_) hdvv)
    rcases List.mem_append.1 hq with hq | hq
    · exact h1 q hq
    · exact (hpr.wf (hr.wf hwf.storeWellDefined).1).2 q hq
  generalize c.inlStore ρ₀.factory (ptStore c.nm (pts ++ pts2) dv) = σ at hT hσ ⊢
  rw [hcm] at hT
  have hfresh : ∀ y ∈ (vc.defs ++ D).map (·.1), ∀ x n τ, TyOf c.tys x τ →
      incarnate (P := Expression) (Naming.avoiding names) x n ≠ y :=
    fun y hy x n _ _ he => hDn y hy ⟨x, n, he.symm⟩
  obtain ⟨w1, w2, w3⟩ := defsTy_store (F := ρ₀.factory) (vc.defs ++ D) [] σ hσ hT
    (fun _ h => nomatch h) hD1 hfresh
  have hsub : ∀ y ∈ allDefNames vc, y ∈ (vc.defs ++ D).map (·.1) := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact List.map_subset _ (List.subset_append_left _ _) hy
    · obtain ⟨o, ho, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
      exact List.mem_map_of_mem (hD3 o ho d hd)
  let σ' : SemanticStore Expression := fun y =>
    if y ∈ allDefNames vc then defStore ρ₀.factory σ (vc.defs ++ D) y else σ y
  have hσ' : WellFormedStore σ' ρ₀.factory := fun y v hv => by
    simp only [σ'] at hv
    split at hv
    · exact w1 y v hv
    · exact hσ y v hv
  -- `σ'` agrees with the evaluated definitions on every variable an obligation reads.
  have hagr : ∀ e ∈ allExprs vc, ∀ z ∈ HasFvars.getFvars (P := Expression) e,
      σ' z = defStore ρ₀.factory σ (vc.defs ++ D) z := by
    intro e he z hz
    simp only [σ']
    split
    · rfl
    · rename_i hzD
      rcases hfv e he z hz with hi | hi
      · exact (w2 z fun h => hDn z h hi).symm
      · exact absurd hi hzD
  have hdef' : ∀ d ∈ vc.defs ++ D, d.1 ∈ allDefNames vc → d.2 ∈ allExprs vc →
      ∃ v, σ' d.1 = some v ∧ Expression.eval ρ₀.factory σ' d.2 = some v ∧
        HasVal.valueOfTy ρ₀.factory v (.forAll [] .bool) := by
    intro d hd hdN hdE
    obtain ⟨v, h1, h2, h3⟩ := w3 d hd
    refine ⟨v, by simp only [σ', hdN, ↓reduceIte]; exact h1, ?_, h3⟩
    rw [← h2]
    exact coreEvaluator_WellFormedSemanticEvalExprCongr _ d.2 σ' _ hσ' w1 (hagr d.2 hdE)
  have hdN : ∀ d ∈ vc.defs, d.1 ∈ allDefNames vc := fun d hd =>
    List.mem_append_left _ (List.mem_map_of_mem hd)
  have hdE : ∀ d ∈ vc.defs, d.2 ∈ allExprs vc := fun d hd =>
    List.mem_append_left _ (List.mem_map_of_mem hd)
  have hgN : ∀ o ∈ vc.obligations, ∀ d ∈ o.goalDefs, d.1 ∈ allDefNames vc := fun o ho d hd =>
    List.mem_append_right _ (List.mem_flatMap.2 ⟨o, ho, List.mem_map_of_mem hd⟩)
  have hgE : ∀ o ∈ vc.obligations, ∀ d ∈ o.goalDefs, d.2 ∈ allExprs vc := fun o ho d hd =>
    List.mem_append_right _ (List.mem_flatMap.2 ⟨o, ho,
      List.mem_append_left _ (List.mem_map_of_mem hd)⟩)
  have hD : ∀ d ∈ vc.defs, ∃ v, σ' d.1 = some v ∧ Expression.eval ρ₀.factory σ' d.2 = some v ∧
      HasVal.valueOfTy ρ₀.factory v (.forAll [] .bool) := fun d hd =>
    hdef' d (List.mem_append_left _ hd) (hdN d hd) (hdE d hd)
  have hG : ∀ o ∈ vc.obligations, ∀ d ∈ o.goalDefs, ∃ v, σ' d.1 = some v ∧
      Expression.eval ρ₀.factory σ' d.2 = some v ∧
      HasVal.valueOfTy ρ₀.factory v (.forAll [] .bool) := fun o ho d hd =>
    hdef' d (hD3 o ho d hd) (hgN o ho d hd) (hgE o ho d hd)
  have hevb : ∀ e v, Expression.eval ρ₀.factory σ' e = some v →
      HasVal.valueOfTy ρ₀.factory v (.forAll [] .bool) → ∃ b, EvB ρ₀.factory σ' e b := by
    intro e v he hv
    rcases valueOfTy_bool ρ₀.factory v hv with rfl | rfl
    · exact ⟨true, he⟩
    · exact ⟨false, he⟩
  have hT' : TyEnv ρ₀.factory (Naming.avoiding names) c.tys σ' := fun x n τ hx => by
    have hn : incarnate (P := Expression) (Naming.avoiding names) x n ∉ allDefNames vc :=
      fun h => hnI _ h ⟨x, n, rfl⟩
    simp only [σ', hn, ↓reduceIte]
    exact hT x n τ hx
  refine ⟨σ', ⟨hσ', fun d hd => ?_, fun o ho d hd => ?_, fun d hd => ?_, fun o ho d hd => ?_,
    fun y t ⟨e, he, hy⟩ hyD => ?_⟩, fun y hy => by simp [σ', hy], fun l' b' hb' cmd hm => ?_⟩
  · obtain ⟨v, h1, h2, -⟩ := hD d hd
    exact h1.trans h2.symm
  · obtain ⟨v, h1, h2, -⟩ := hG o ho d hd
    exact h1.trans h2.symm
  · obtain ⟨v, -, h2, h3⟩ := hD d hd
    exact hevb _ v h2 h3
  · obtain ⟨v, -, h2, h3⟩ := hG o ho d hd
    exact hevb _ v h2 h3
  · obtain ⟨x, n, rfl, hx⟩ := hann e he y t hy hyD
    exact hT' x n t hx
  · refine condBool_of_pt hT' ?_
    rw [← hcm]
    exact c.pcfg_typed (hcm ▸ hinj) hbt l' cmd
      (by simp only [cmdsOf, hb', Option.map_some, Option.getD_some]; exact hm)

end
end Core.PassiveVC

namespace Core.PassiveVC
open Imperative Imperative.PassiveVCGen Imperative.BigStep Imperative.StructuredToPassiveCFG
  Imperative.Specification Imperative.Specification.Transform Core.Logic
public section

/-- **The obligation body over-approximates the runs of a converted CFG**: for a CFG `cfg`
    whose bracketing `verifyCFG p cfg` satisfies `CFGPreN` and converts to `pcfg`, with the
    definitional obligations `vc` of `pcfg` and their obligation variables `vars`, from an entry
    `ρ₀` of `verifyCFG p cfg` whose factory resolves the Boolean connectives: the obligation
    body, run from `ρ₀`'s factory and the empty store, has for every run of `verifyCFG p cfg`
    from `ρ₀` a run reflecting its last failure up to metadata (`ClaimReflectedMdExt`), for
    every terminating run a terminating run, and satisfies `BlockInitEnvWF (cfgTgtParams
    params)` there. -/
theorem cfgCore_at (π : String → Option Procedure) (params : InitEnvWFParams)
    {method : PassiveVCGen.VcMethod} {p : Procedure} {cfg : DetCFG} {pcfg : PCFG Expression}
    {lk : String → String} {names : List String} {vc : DefVC Expression}
    {vars : List (Expression.Ident × Lambda.LMonoTy)}
    (hconv : convert (verifyCFG p cfg) = .ok pcfg)
    (hdo : defObligations method pcfg lk isFunctionTy beqIM true (Naming.avoiding names) = .ok vc)
    (hvars : obligationVars p.header.name.name
      (vc.defs.map (·.1) ++ vc.obligations.flatMap (·.goalDefs.map (·.1)))
      (vc.defs.map (·.2) ++
        vc.obligations.flatMap fun o => o.goalDefs.map (·.2) ++ [o.facts, o.pre, o.goal]) =
      .ok vars)
    (hCP : CFGPreN (verifyCFG p cfg)) {ρ₀ : Imperative.Env Expression}
    (hwf : CFGInitEnvWF params (verifyCFG p cfg) ρ₀) (hBC : BoolConnectivesResolved ρ₀.factory) :
    (∀ c trace, StepCFGStarE Expression (EvalCommandE π)
        (.atBlock (verifyCFG p cfg) (verifyCFG p cfg).entry ρ₀) trace c →
      ∃ cT trace', StepStmtStarE Expression (EvalCommandE π)
        (.stmts (vc.obligations.foldl (obStep p.header.name.name vc.defs)
          ((vars.map obVarDecl).toArray, 0)).1.toList { ρ₀ with store := fun _ => none })
        trace' cT ∧ ClaimReflectedMdExt trace trace') ∧
    (∀ ρ' trace, StepCFGStarE Expression (EvalCommandE π)
        (.atBlock (verifyCFG p cfg) (verifyCFG p cfg).entry ρ₀) trace (.terminal ρ') →
      ∃ ρ'' trace', StepStmtStarE Expression (EvalCommandE π)
        (.stmts (vc.obligations.foldl (obStep p.header.name.name vc.defs)
          ((vars.map obVarDecl).toArray, 0)).1.toList { ρ₀ with store := fun _ => none })
        trace' (.terminal ρ'')) ∧
    BlockInitEnvWF (cfgTgtParams params) (vc.obligations.foldl (obStep p.header.name.name
      vc.defs) ((vars.map obVarDecl).toArray, 0)).1.toList { ρ₀ with store := fun _ => none } := by
  obtain ⟨hann, hρ⟩ := cfgTyping_of_pre params method p cfg hCP pcfg lk names vc hconv hdo
  obtain ⟨hinh, dv, hdv, hst⟩ := hρ ρ₀ hwf hBC
  obtain ⟨-, -, hcl, hddr⟩ := hCP
  obtain ⟨hvnd, hcl', hgcl, hocl, hxt, hann'⟩ := obligation_closure hdo hvars
  have hW := hwf.toWellFormedSemanticEval
  have htv' : ∀ σ : SemanticStore Expression,
      (∀ y t, (∃ e ∈ allExprs vc, (y, some t) ∈ Lambda.LExpr.freeVars e) →
        y ∉ allDefNames vc → ∃ v, σ y = some v ∧ HasVal.valueOfTy ρ₀.factory v (.forAll [] t)) →
      ∀ xt ∈ vars, ∃ v, σ xt.1 = some v ∧ HasVal.valueOfTy ρ₀.factory v (.forAll [] xt.2) :=
    fun _ h xt hm => h _ _ (hxt xt hm).1 (hxt xt hm).2
  refine ⟨fun cfg' trace hrun => ?_, fun ρ' trace hrun => ?_,
    obligationBody_gate hwf hvars hcl' hgcl hocl
      (fun xt hm => hinh _ _ (hxt xt hm).1 (hxt xt hm).2) (hann' hann)⟩
  · by_cases hc : ∃ k a e, WP.ClaimK k a e trace
    · obtain ⟨k, a, e, hk⟩ := hc
      obtain ⟨j, o, ext, σ', hj, hk', hl, hm, hgood, hf, hp, hg⟩ :=
        cfg_prefix_obligation hconv hdo hcl hddr hW hwf.storeWellDefined hBC hdv hst hrun hk
      obtain ⟨hσ', hds, hgs, hdb, hgb, htv⟩ := hgood
      obtain ⟨tr, hbr, hclaim⟩ := target_reach hW.var hW.exprCongr hσ' p.header.name.name hvnd
        hcl' hgcl hocl (htv' σ' htv) hds hdb hgs hgb hj hf hp hg
      obtain ⟨cfgT, hstar⟩ := breach_star hW.bool hbr
      refine ⟨cfgT, tr, Core.Logic.star_core π hstar, fun k2 a2 e2 hk2 => ?_⟩
      obtain ⟨rfl, rfl, rfl⟩ := claimK_unique hk hk2
      refine ⟨ext.push ⟨.label sourceProcKey, .msg p.header.name.name⟩, o.goal, ?_⟩
      have hid : ({ a2 with md := a2.md ++ ext.push ⟨.label sourceProcKey,
          .msg p.header.name.name⟩ } : AssertId Expression) =
          { label := o.label,
            md := (o.md.pushElem (.label sourceProcKey) (.msg p.header.name.name)) } := by
        rw [hl, hm, MetaData.pushElem, Array.push_eq_append, Array.push_eq_append,
          Array.append_assoc]
      rw [hid, ← hk']
      exact hclaim
    · exact ⟨_, [], .refl _, fun k a e hk => absurd ⟨k, a, e, hk⟩ hc⟩
  · obtain ⟨σ', hσ', hds, -, hdb, -, htv⟩ := cfg_terminal_store hconv hdo hW hst hrun
    obtain ⟨σf, hbr⟩ := target_terminates hW.var hW.exprCongr hσ' p.header.name.name
      (obs := vc.obligations) hvnd hcl' (htv' σ' htv) hds hdb
    exact ⟨_, [], Core.Logic.star_core π (brun_star hW.bool hbr)⟩

/-- **The obligation procedure of a CFG body over-approximates its failing prefixes.**  For a
    procedure `p` with the CFG body `cfg` whose obligation procedure (`obligationProc`, in either
    calculus) is `p'`: the body of `p'` is a structured list `ss'`, run in
    `coreBlockTerminalExits` (an exit read as termination, as in the CFG language), and from
    every environment `ρ₀` satisfying `CFGInitEnvWF params`, with `verifyCFG p cfg` satisfying
    `CFGPre`:
    * every finite run of `verifyCFG p cfg` from `ρ₀` has a finite run of `ss'` from `ρ₀`'s
      factory and the empty store reflecting its last failure up to metadata
      (`ClaimReflectedMdExt`);
    * every terminating run of `verifyCFG p cfg` has a terminating run of `ss'`;
    * `ss'` satisfies `BlockInitEnvWF (cfgTgtParams params)` there.

    The theorem holds only for CFG bodies satisfying `CFGPre`, which is assumed: no lemma derives
    it from type checking (see the docstring of `CFGPre`). -/
theorem obligationProc_cfg_overapproximatesTraces (π : String → Option Procedure)
    (params : InitEnvWFParams) (method : PassiveVCGen.VcMethod) (prefixes avoid : List String)
    {p p' : Procedure} {cfg : DetCFG} {o : Bool} (hb : p.body = .cfg cfg o)
    (h : obligationProc method prefixes p avoid = .ok p') :
    ∃ ss', p'.body = .structured ss' false ∧
      OverapproximatesTraces2UptoWhen ClaimReflectedMdExt (fun _ _ => True)
        EmptyStoreEntry (fun _ _ => True) (EventLang.coreCFG π) (coreBlockTerminalExits π)
        (fun _ => some ss') (fun c => c = verifyCFG p cfg ∧ CFGPre c)
        params (cfgTgtParams params) := by
  obtain ⟨vc, vars, hpo, hvars, hbody⟩ := obligationProc_ok h
  obtain ⟨pcfg, lk, names, hconv, hdo⟩ := procObligations_cfg hb hpo
  refine ⟨_, hbody, ?_⟩
  intro st st' hT hpre ρ₀ ρ₀' hRin hwf
  cases Option.some.inj hT
  obtain ⟨rfl, hCP⟩ := hpre
  obtain ⟨rfl, hBC⟩ := hRin
  obtain ⟨hp, ht, hg⟩ := cfgCore_at π params hconv hdo hvars hCP.toN hwf hBC
  refine ⟨hp, fun ρ' trace hrun => ?_, fun _ ρ' trace hrun => ?_, hg⟩ <;>
  · obtain ⟨ρ'', trace', h⟩ := ht ρ' trace hrun
    exact ⟨ρ'', trace', h, trivial, trivial⟩

end
end Core.PassiveVC
